import Quadrisecants.BoundaryProduct
import Quadrisecants.ChartTransport
import Quadrisecants.Clutching

/-! The boundary map of the secant family detects a nontrivial
complex line bundle on the punctured target. -/

namespace Quadrisecants.Family.Patch

open Set Spin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K} (P : Patch w L U)

theorem product_obstruction : ¬ Section P.product := by
  rintro ⟨v,cv,hv⟩
  exact P.index.no_vector P.height.1 v cv hv

theorem obstruction :
    ∃ χ : E → ℂ × ℝ, Continuous χ ∧ (∀ y, χ y = 0 ↔ y = 0) ∧
      ¬ Section (χ ∘ P.boundary) := by
  let _ : CompactSpace (frontier P.solid) := isCompact_iff_compactSpace.mp P.compact_edge
  obtain ⟨χ,cχ,hχ,eχ⟩ :=
    w.H.detect P.product P.continuous_product P.product_ne P.product_above
  obtain ⟨F,G,cF,cG,hF,hJ,hG,nF,nG⟩ := P.deformations
  have a := transport (χ ∘ F) (cχ.comp cF)
    (fun v e => nF v ((hχ _).mp e))
  have b := transport (χ ∘ G) (cχ.comp cG)
    (fun v e => nG v ((hχ _).mp e))
  simp only [Function.comp_apply,hF,hJ,hG] at a b
  exact ⟨χ,cχ,hχ,fun hs => P.product_obstruction (eχ.mp (b.mpr (a.mp hs)))⟩

end Quadrisecants.Family.Patch

