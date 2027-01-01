import Quadrisecants.Families

/-!
# Recurring obstructions at a wild point

Either a single type of obstruction occurs on arbitrarily small intervals,
or there is already a four-point collinear set. In the first case we can
demand fresh components, avoiding any finite list even if it was chosen
before the scale. The supporting lines of a linked pair are distinct.
-/

namespace Quadrisecants.Recurrence

open Set Filter
open scoped Topology
open Quadrisecants.Families Quadrisecants.Obstruction Quadrisecants.EndsOfPairs
open Quadrisecants.Wild Quadrisecants.Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

def Inversions (γ : ℝ → E) (B : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ F : Set (Set (ℝ × ℝ)), F.Finite →
    ∃ p ∈ rayPairs γ b, invPair γ p ∧
      ∃ C ∈ compacts γ B ∪ reversedFolds γ B, p ∈ C ∧ C ∉ F

def Crossings (γ : ℝ → E) (B : ℝ) : Prop :=
  ∀ b : ℝ, 0 < b → ∀ F : Set (Set (ℝ × ℝ)), F.Finite →
    ∃ p ∈ rayPairs γ b, ∃ q ∈ rayPairs γ b,
      linked γ p q ∧ p.1 < q.1 ∧ p.2 < q.2 ∧
      look γ q.1 ≠ look γ p.1 ∧ look γ q.1 ≠ -look γ p.1 ∧
      ∃ C ∈ compacts γ B, p ∈ C ∧ C ∉ F ∧
      ∃ D ∈ compacts γ B, q ∈ D ∧ D ∉ F ∧ C ≠ D

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem recurring (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B))
    (hi : InjOn γ (Icc (-B) B)) (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0))
    (hk : marked (γ '' Icc (-B) B) = ∅) :
    Inversions γ B ∨ Crossings γ B := by
  have ht := visits_of_empty hB hi hk
  obtain ⟨r,hr,hloc⟩ := locate hB hc hi hw ht
  have fresh (b : ℝ) (hb : 0 < b) (F : Set (Set (ℝ × ℝ))) (hf : F.Finite) :
      ∃ d ∈ Ioc 0 b, d ≤ B ∧ ∀ p ∈ rayPairs γ d,
        invPair γ p ∨ (p.1 < 0 ∧ 0 < p.2) →
        ∃ C ∈ compacts γ B ∪ reversedFolds γ B, p ∈ C ∧ C ∉ F := by
    obtain ⟨e,he,hd⟩ := avoid_finite hB hc hi hw ht
      (hf.inter_of_left (components (look γ) B)) inter_subset_right
    let d := min b (min r e)
    have hle : d ≤ min r e := min_le_right _ _
    have h₁ := hle.trans (min_le_left _ _)
    refine ⟨d,⟨lt_min hb (lt_min hr.1 he.1),min_le_left _ _⟩,h₁.trans hr.2.le,?_⟩
    intro p hp h
    obtain ⟨C,hC,hpC⟩ := hloc p (monotone_pairs h₁ hp) h
    refine ⟨C,hC,hpC,fun hF => ?_⟩
    have hm : C ∈ components (look γ) B := hC.elim (fun a => a.1) (fun a => a.1)
    exact disjoint_left.mp (hd C ⟨hF,hm⟩)
      (monotone_pairs (hle.trans (min_le_right _ _)) hp) hpC
  by_cases h : ∀ b : ℝ, 0 < b → ∃ p ∈ rayPairs γ b, invPair γ p
  · left
    intro b hb F hf
    obtain ⟨d,hd,_,hle⟩ := fresh b hb F hf
    obtain ⟨p,hp,hi⟩ := h d hd.1
    exact ⟨p,monotone_pairs hd.2 hp,hi,hle p hp (.inl hi)⟩
  right
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  intro b hb F hf
  obtain ⟨d,hd,hdB,hle⟩ := fresh (min a b) (lt_min ha hb) F hf
  have db := hd.2.trans (min_le_right _ _)
  rcases small_witness hc hi hw hd.1 hdB with ⟨p,hp,hp'⟩|⟨p,hp,q,hq,hlink⟩
  · exact (hn p (monotone_pairs (hd.2.trans (min_le_left _ _)) hp) hp').elim
  have h₁ := hlink.2.2.1.trans_lt hlink.2.2.2.1
  have h₂ := hlink.2.2.2.2.1.trans_le hlink.2.2.2.2.2
  have compact (x) (hx : x ∈ rayPairs γ d) (h : x.1 < 0 ∧ 0 < x.2) :
      ∃ C ∈ compacts γ B, x ∈ C ∧ C ∉ F := by
    obtain ⟨C,hC,hxC⟩ := hle x hx (.inr h)
    exact ⟨C,hC.resolve_right (fun h' => fold_same_side h'.2.1 hxC.1 h),hxC⟩
  obtain ⟨C,hC,hpC,hCf⟩ := compact _ hp ⟨h₁,hlink.2.2.2.2.1⟩
  obtain ⟨D,hD,hqD,hDf⟩ := compact _ hq ⟨hlink.2.2.2.1,h₂⟩
  obtain ⟨h₃,h₄,h₅,h₆⟩ := strict_link hB hi hk
    (monotone_pairs hdB hp) (monotone_pairs hdB hq) hlink
  refine ⟨p,monotone_pairs db hp,q,monotone_pairs db hq,hlink,h₃,h₄,h₅,h₆,
    C,hC,hpC,hCf,D,hD,hqD,hDf,?_⟩
  rintro rfl
  have hs : C ⊆ rayPairs γ B := by
    intro u hu
    have h := component_subset hC.1 hu
    exact ⟨⟨dom_subset h.1.1,dom_subset h.1.2⟩,h.2⟩
  rcases Matching.radial_order hc hi ⟨neg_nonpos.mpr hB.le,hB.le⟩
      (component_connected hC.1).2 hs with hl|hl
  · exact lt_asymm (hl q hqD) hlink.2.1
  · exact lt_asymm (hl p hpC) hlink.1

omit [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Reduce a local counting problem to one nonflat arc without markings. -/
theorem local_arc {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) {p : E} (hp : p ∈ wildSet (range k))
    {U : Set E} (hu : U ∈ 𝓝 p) :
    (marked (range k ∩ U)).Infinite ∨
    ∃ (γ : ℝ → E) (B : ℝ), 0 < B ∧ ContinuousOn γ (Icc (-B) B) ∧
      InjOn γ (Icc (-B) B) ∧ γ 0 = p ∧ γ '' Icc (-B) B ⊆ range k ∩ U ∧
      marked (γ '' Icc (-B) B) = ∅ ∧ ¬FlatAt (γ '' Icc (-B) B) (γ 0) := by
  obtain ⟨⟨s,rfl⟩,hw⟩ := hp
  by_cases hl : HasLocalQuad (range k ∩ U) (k s)
  · exact .inl (infinite_marked hl)
  right
  unfold HasLocalQuad at hl
  push Not at hl
  obtain ⟨V,hV,hn⟩ := hl
  obtain ⟨f,B,hB,hc,hi,h0,hsub,hg⟩ := shrink_arc hk s (inter_mem hu hV)
  have sub : f '' Icc (-B) B ⊆ range k ∩ U :=
    fun _ h => ⟨(hsub h).1,(hsub h).2.1⟩
  have he : marked (f '' Icc (-B) B) = ∅ :=
    eq_empty_of_forall_notMem fun Q hQ =>
      hn Q (marked_mono sub hQ) (fun _ h => (hsub (hQ.1 h)).2.2)
  refine ⟨f,B,hB,hc,hi,h0,sub,he,?_⟩
  rw [h0]
  exact fun h => hw ((flatAt_congr hg).mp h)

/-- Every wild point yields infinitely many local markings or a local arc
with one of two recurrent types of trisecant configurations. -/
theorem local_alternatives {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) {p : E} (hp : p ∈ wildSet (range k))
    {U : Set E} (hu : U ∈ 𝓝 p) :
    (marked (range k ∩ U)).Infinite ∨
    ∃ (γ : ℝ → E) (B : ℝ), 0 < B ∧ ContinuousOn γ (Icc (-B) B) ∧
      InjOn γ (Icc (-B) B) ∧ γ 0 = p ∧ γ '' Icc (-B) B ⊆ range k ∩ U ∧
      marked (γ '' Icc (-B) B) = ∅ ∧ (Inversions γ B ∨ Crossings γ B) := by
  rcases local_arc hk hp hu with h | ⟨γ,B,hB,hc,hi,h0,sub,he,hw⟩
  · exact .inl h
  exact .inr ⟨γ,B,hB,hc,hi,h0,sub,he,recurring hB hc hi hw he⟩

end Quadrisecants.Recurrence
