import Quadrisecants.Windows

/-!
# Remembering angular values on compact sets

The auxiliary homeomorphism is chosen separately for each compact set
of parameters not involved in an earlier deletion. There is no need to
choose one angular change on the whole complement of the deleted set.
-/
namespace Quadrisecants.Agreement

open Set Angular EndsOfPairs Families Obstruction Pipeline Windows

variable {E : Type*} [NormedAddCommGroup E]
variable {f h k : ℝ → E} {T : Set ℝ} {D V : Set (ℝ × ℝ)}

def Matches (h f : ℝ → E) (T : Set ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ K ⊆ T, IsCompact K → Disjoint K (used D) →
    ∃ H : E ≃ₜ E, (∀ v, ‖H v‖ = ‖v‖) ∧ ∀ t ∈ K, H (h t) = f t

theorem identity (h : ℝ → E) (T : Set ℝ) : Matches h h T ∅ :=
  fun _ _ _ _ => ⟨Homeomorph.refl E,fun _ => rfl,fun _ _ => rfl⟩

theorem used_mono (hs : D ⊆ V) : used D ⊆ used V :=
  union_subset_union (image_mono hs) (image_mono hs)

theorem Matches.next (ha : Matches h f T D) (hb : Matches f k T (V \ D)) :
    Matches h k T (D ∪ V) := by
  intro K hs hc hd
  obtain ⟨A,hA,he⟩ := ha K hs hc (hd.mono_right (used_mono subset_union_left))
  obtain ⟨B,hB,hf⟩ := hb K hs hc
    (hd.mono_right (used_mono (sdiff_subset.trans subset_union_right)))
  exact ⟨A.trans B,fun x => (hB _).trans (hA x),fun t ht =>
    (congrArg B (he t ht)).trans (hf t ht)⟩

variable [InnerProductSpace ℝ E] {γ ξ : ℝ → E} {c : ℝ}

theorem earlier_eq (hs : rayPairs ξ c ⊆ rayPairs γ c)
    {s t : ℝ} (h₁ : s ∈ punctured (-c) c 0) (h₂ : t ∈ punctured (-c) c 0)
    (he : look ξ s = look ξ t) : look γ s = look γ t := by
  rcases lt_trichotomy s t with h|h|h
  · exact (hs (show (s,t) ∈ rayPairs ξ c from ⟨⟨h₁,h₂⟩,h,he⟩)).2.2
  · rw [h]
  · exact (hs (show (t,s) ∈ rayPairs ξ c from ⟨⟨h₂,h₁⟩,h,he.symm⟩)).2.2.symm

theorem at_most_two (htwo : AtMostTwo γ c) (hs : rayPairs ξ c ⊆ rayPairs γ c) :
    AtMostTwo ξ c := by
  intro v
  let F := {t ∈ punctured (-c) c 0 | look ξ t = v}
  rcases F.eq_empty_or_nonempty with h|⟨s,hh⟩
  · change F.encard ≤ 2
    rw [h,encard_empty]
    exact zero_le
  refine (encard_mono ?_).trans (htwo (look γ s))
  intro t ht
  exact ⟨ht.1,earlier_eq hs ht.1 hh.1 (ht.2.trans hh.2.symm)⟩

/-- The bounds refer to the actual homeomorphism. The matching
condition refers to its angular action on the tracked arc. -/
structure Move (γ : ℝ → E) (c : ℝ) (V : Set (ℝ × ℝ)) (ε : ℝ) (g : E ≃ₜ E) : Prop where
  zero : g 0 = 0
  norm : ∀ x, ‖g x‖ = ‖x‖
  uc : UniformContinuous g.symm
  move : ∀ x, dist x (g x) ≤ ε
  angle : ∀ x, dist (Columns.direction x) (Columns.direction (g x)) ≤ ε
  exact_pairs : rayPairs (g ∘ γ) c = rayPairs γ c \ V
  matches_on : Matches (look γ) (look (g ∘ γ)) (punctured (-c) c 0) V

end Quadrisecants.Agreement
