import Quadrisecants.Rails
import Quadrisecants.CellSize

/-!
# Finitely many crossings in a bounded part of the strip

Only finitely many rows start before a given longitudinal cutoff.
Each row has a finite, possibly different, number of faces.
-/

namespace Quadrisecants.Zipper

open Set Crossings

variable {δ : ℕ → ℝ} (G : Spacing.Grid δ) (Z : Rows G.w) (C : Rails G.w)

theorem bounded_faces (n : ℕ) :
    {q : Face G.w | G.s q.val.1 ≤ (n : ℝ)}.Finite := by
  let row (i : ℕ) := Prod.mk i '' Iio (G.w i + G.w (i+1))
  have h : (⋃ i ∈ {i | G.s i ≤ (n : ℝ)}, row i).Finite :=
    (G.finite n).biUnion fun i _ => (finite_Iio _).image (Prod.mk i)
  refine h.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
  intro q hq
  exact mem_iUnion₂.mpr ⟨q.val.1,hq,q.val.2,q.property,rfl⟩

/-- Crossing edges incident to any of the bounded rows form a finite set. -/
theorem bounded (n : ℕ) :
    {u : Vert (mesh Z C) | ∃ q, u.val ⊆ face Z q ∧ G.s q.val.1 ≤ (n : ℝ)}.Finite := by
  have hf (q : Face G.w) : (face Z q).Finite :=
    finite_of_ncard_ne_zero (by rw [triangle]; decide)
  have h : (⋃ q ∈ {q : Face G.w | G.s q.val.1 ≤ (n : ℝ)}, 𝒫 (face Z q)).Finite :=
    (bounded_faces G n).biUnion fun q _ => (hf q).powerset
  refine h.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
  rintro u ⟨q,hq,hs⟩
  exact mem_iUnion₂.mpr ⟨q,hs,hq⟩

end Quadrisecants.Zipper
