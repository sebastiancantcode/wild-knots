import Quadrisecants.SecantPatch
import Quadrisecants.VisibleCover
import Mathlib.Analysis.Convex.Contractible

namespace Quadrisecants.Family

open Set Columns

/-- Every patch rectangle is nonempty and convex. -/
theorem Rect.contractible (R : Rect) : ContractibleSpace R.base := by
  have h : Convex ℝ R.base := (convex_Icc _ _).prod (convex_Icc _ _)
  exact h.contractibleSpace ⟨(R.l,0),left_mem_Icc.mpr R.lr.le,neg_nonpos.mpr R.ht.le,R.ht.le⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K L U : Set E}

/-- The two vertical visibility regions cover the complement of all hits
in a patch. Each is contractible and their overlap is the family of full
columns missing the closed set. -/
theorem Patch.cover {w : Window K} (P : Patch w L U) :
    let Z := hits (fun i : P.R.base => w.p.point i) (fun i : P.R.base => w.q.point i) P.η L
    let D := (univ : Set P.R.base) ×ˢ Icc (-P.η) P.η
    let A := upward Z
    let B := downward Z
    IsOpen A ∧ IsOpen B ∧ (A ∩ D) ∪ (B ∩ D) = D \ Z ∧
      ContractibleSpace ↥(A ∩ D) ∧ ContractibleSpace ↥(B ∩ D) ∧
      (A ∩ D) ∩ (B ∩ D) = (Prod.fst '' Z)ᶜ ×ˢ Icc (-P.η) P.η := by
  let _ : CompactSpace P.R.base := isCompact_iff_compactSpace.mp P.R.compact
  let _ : ContractibleSpace P.R.base := P.R.contractible
  refine visible_cover P.height.1 P.graph ?_
  intro i z hz
  obtain ⟨h₁,h₂⟩ := mem_hits.mp hz
  exact (P.clearance i i.property z h₁ h₂).trans (half_lt_self P.height.1)

end Quadrisecants.Family
