import Quadrisecants.GridIndex
import Quadrisecants.MovingDiagram

/-! All restrictions inside the ball, including disconnected ones,
have the same total winding number. -/

namespace Quadrisecants.Family.Patch.Moving

open Set Metric Trace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K} {P : Patch w L U} {ε : ℝ}
  (h : P.Moving ε) {O : Set E}

def whole (h : P.Moving ε) := h.diagram (O := ball 0 ε) Subset.rfl

def center (h : P.Moving ε) : ↥(ball (0 : E) ε) := ⟨0,mem_ball_self h.size.1⟩

def winding (h : P.Moving ε) : ℤ := h.whole.count h.center univ

theorem nonzero (h : P.Moving ε) : h.winding ≠ 0 :=
  h.whole.full_nonzero (y := h.center) h.index

theorem fixed_total (s : O ⊆ ball (0 : E) ε) (y : O) :
    (h.diagram s).count y univ = h.winding := by
  let _ : PreconnectedSpace ↥(ball (0 : E) ε) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : E) ε).isPreconnected
  let z : ↥(ball (0 : E) ε) := ⟨y.val,s y.property⟩
  have he : (h.diagram s).count y univ = h.whole.count z univ := by
    rw [(h.diagram s).full,h.whole.full]
    rfl
  exact he.trans (h.whole.constant z h.center)

/-- The actual box has a local index, with no external degree assumption. -/
def localIndex (h : P.Moving ε) (s : O ⊆ ball (0 : E) ε) :
    LocalIndex (restricted P.mapPoint P.solid O) :=
  (h.diagram s).localIndex h.nonzero (h.fixed_total s)

theorem covers (h : P.Moving ε) : ball (0 : E) ε ⊆ P.mapPoint '' P.solid := by
  intro y hy
  obtain ⟨a,ha⟩ := (h.localIndex (O := ball (0 : E) ε) Subset.rfl).surjective ⟨y,hy⟩
  exact ⟨a,a.property.1,congrArg Subtype.val ha⟩

theorem contained (h : P.Moving ε) : ball (0 : E) ε ⊆ U :=
  h.covers.trans (image_subset_iff.mpr P.maps)

end
end Quadrisecants.Family.Patch.Moving
