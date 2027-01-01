import Quadrisecants.FoldTails

/-!
# The remaining folds at an intermediate stage

At the start of the fold phase the tail relation is the union of whole
original components. Removing the traces of selected reversed folds
therefore removes whole components. A single surviving pair in a proposed
trace certifies that the entire original fold is still present.
-/

namespace Quadrisecants.FoldState

open Set Quadrisecants.Angular Quadrisecants.Families Quadrisecants.FoldTails
open Quadrisecants.Matching Quadrisecants.Obstruction Quadrisecants.EndsOfPairs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ η ξ : ℝ → E} {a b c B : ℝ} {A : Set (Set (ℝ × ℝ))}
  {C D V : Set (ℝ × ℝ)} {p : ℝ × ℝ}

def patches (γ : ℝ → E) (B a b : ℝ) : Set (Set (ℝ × ℝ)) :=
  (fun C => C ∩ (tails a b ×ˢ tails a b)) '' reversedFolds γ B

theorem patches_countable (htwo : TwoVisits γ B) : (patches γ B a b).Countable :=
  (FoldCover.reversedFolds_countable htwo).image _

private theorem restrict_pairs (ha : a ≤ c) (hb : b ≤ c) :
    pairs (look ξ) (tails a b) = rayPairs ξ c ∩ (tails a b ×ˢ tails a b) := by
  have ht := (tails_subset ha hb).trans dom_subset
  exact Subset.antisymm
    (fun _ hp => ⟨⟨⟨ht hp.1.1, ht hp.1.2⟩, hp.2⟩, hp.1⟩)
    (fun _ hp => ⟨hp.2, hp.1.2⟩)

theorem current_eq (ha : a ≤ c) (hb : b ≤ c)
    (hη : pairs (look η) (tails a b) = ⋃₀ whole γ B a b)
    (hξ : rayPairs ξ c = rayPairs η c \ ⋃₀ A) :
    pairs (look ξ) (tails a b) = (⋃₀ whole γ B a b) \ ⋃₀ A := by
  rw [← hη, restrict_pairs ha hb, restrict_pairs ha hb, hξ]
  exact Set.ext fun _ => ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩

theorem current_subset (ha : a ≤ c) (hb : b ≤ c)
    (hη : pairs (look η) (tails a b) = ⋃₀ whole γ B a b)
    (hξ : rayPairs ξ c = rayPairs η c \ ⋃₀ A) :
    pairs (look ξ) (tails a b) ⊆ ⋃₀ whole γ B a b :=
  (current_eq ha hb hη hξ).subset.trans sdiff_subset

private theorem component_eq (hc : C ∈ components (look γ) B)
    (hd : D ∈ components (look γ) B) (hp : p ∈ C) (hq : p ∈ D) : C = D := by
  obtain ⟨x, _, rfl⟩ := hc
  obtain ⟨y, _, rfl⟩ := hd
  exact (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hq).symm

/-- A proposed trace meeting a retained component equals that component.
The retained component already lies wholly inside the tail square. -/
theorem patch_eq (hV : V ∈ patches γ B a b) (hD : D ∈ whole γ B a b)
    (hp : p ∈ V) (hq : p ∈ D) : V = D := by
  obtain ⟨C, hc, rfl⟩ := hV
  have he := component_eq hc.1 hD.1 hp.1 hq
  subst C
  obtain ⟨_, l, u, r, hf, hs⟩ := hD
  refine inter_eq_self_of_subset_left ?_
  intro q hm
  obtain ⟨h₁, h₂⟩ := coordinates hf hm
  exact ⟨hs ⟨h₁.1, (h₁.2.trans hf.right_lt).le⟩, hs ⟨(hf.left_lt.trans h₂.1).le, h₂.2⟩⟩

/-- The state can equivalently be described by deleting whole folds from
the family before taking its union. No finiteness of the history is needed. -/
theorem current_whole (ha : a ≤ c) (hb : b ≤ c)
    (hη : pairs (look η) (tails a b) = ⋃₀ whole γ B a b)
    (hξ : rayPairs ξ c = rayPairs η c \ ⋃₀ A) (hA : A ⊆ patches γ B a b) :
    pairs (look ξ) (tails a b) = ⋃₀ (whole γ B a b \ A) := by
  rw [current_eq ha hb hη hξ]
  ext p
  constructor
  · rintro ⟨⟨D, hd, hp⟩, hn⟩
    exact ⟨D, ⟨hd, fun h => hn ⟨D, h, hp⟩⟩, hp⟩
  · rintro ⟨D, ⟨hd, hn⟩, hp⟩
    refine ⟨⟨D, hd, hp⟩, ?_⟩
    rintro ⟨V, hv, hp'⟩
    exact hn (patch_eq (hA hv) hd hp' hp ▸ hv)

theorem live (ha : a ≤ c) (hb : b ≤ c)
    (hη : pairs (look η) (tails a b) = ⋃₀ whole γ B a b)
    (hξ : rayPairs ξ c = rayPairs η c \ ⋃₀ A) (hA : A ⊆ patches γ B a b)
    (hV : V ∈ patches γ B a b) (hp : p ∈ V ∩ rayPairs ξ c) :
    V ∈ whole γ B a b ∧ V ⊆ pairs (look ξ) (tails a b) := by
  have ht : p ∈ tails a b ×ˢ tails a b := by
    obtain ⟨C, _, rfl⟩ := hV
    exact hp.1.2
  have he := current_whole ha hb hη hξ hA
  have hm : p ∈ pairs (look ξ) (tails a b) := (restrict_pairs ha hb).symm.subset ⟨hp.2, ht⟩
  obtain ⟨D, hd, hp'⟩ := he.subset hm
  rw [patch_eq hV hd.1 hp.1 hp']
  exact ⟨hd.1, fun _ hq => he.symm.subset ⟨D, hd, hq⟩⟩

/-- On the entire punctured compact arc, a current angular fiber lies
inside a single original fiber. This also covers parameters outside the
two open tails. -/
theorem two_visits (hc : c < B) (htwo : TwoVisits γ B)
    (hbase : rayPairs η c = rayPairs γ c \ ⋃₀ compacts γ B)
    (hξ : rayPairs ξ c = rayPairs η c \ ⋃₀ A) (v : E) :
    {t ∈ punctured (-c) c 0 | look ξ t = v}.encard ≤ 2 := by
  have hs : rayPairs ξ c ⊆ pairs (look γ) (domain B) :=
    hξ.subset.trans (sdiff_subset.trans
      (hbase.subset.trans (sdiff_subset.trans (small_subset hc))))
  let F := {t ∈ punctured (-c) c 0 | look ξ t = v}
  rcases F.eq_empty_or_nonempty with he | ⟨s, hsf⟩
  · change F.encard ≤ 2
    rw [he, encard_empty]
    exact zero_le
  refine (encard_mono ?_).trans (htwo (look γ s))
  intro t ht
  rcases lt_trichotomy t s with h | rfl | h
  · have hp : (t, s) ∈ rayPairs ξ c := ⟨⟨ht.1, hsf.1⟩, h, ht.2.trans hsf.2.symm⟩
    exact ⟨(hs hp).1.1, (hs hp).2.2⟩
  · exact ⟨⟨⟨(neg_lt_neg hc).trans_le ht.1.1.1, ht.1.1.2.trans_lt hc⟩, ht.1.2⟩, rfl⟩
  · have hp : (s, t) ∈ rayPairs ξ c := ⟨⟨hsf.1, ht.1⟩, h, hsf.2.trans ht.2.symm⟩
    exact ⟨(hs hp).1.2, (hs hp).2.2.symm⟩

end Quadrisecants.FoldState
