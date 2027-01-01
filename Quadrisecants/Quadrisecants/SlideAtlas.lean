import Quadrisecants.SlideSource
import Quadrisecants.SourceAtlas
import Quadrisecants.SecantImages

/-! The lift and the parallel section needed for a scalar period follow
from two contractions and extension of the period. -/

namespace Quadrisecants.Trace.BasedFrame
open Set Projective SupportDrop Rank Slides
noncomputable section

universe u v t w
variable {X : Type u} {Y : Type v} {ι : Type t} {Z : Type*} {T : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    {o : Y} {V : ι → Set Y} (F : BasedFrame o V) {f : X → Y}
    {W : Set Y} {e : C(Y,Z)} {r : C(Y,T)}

local notation "G" => FundamentalGroup Y o

local notation "H" => FundamentalGroup T (r o)
local notation "R" => MonoidAlgebra ℚ H
local notation "ε" => (augmentation (k := ℚ) (P := H))
local notation "ρ" => (MonoidHom.comp (MonoidAlgebra.of ℚ H) (FundamentalGroup.map r o))

theorem scalar_of_slides (op : ∀ i, IsOpen (V i)) (cv : ∀ y, ∃ i, y ∈ V i)
    (hf : Continuous f) {l : G → ℚ}
    (hl : Crossed (1 : G →* ℚ) l) (ext : Extends o e l) (h : Opposite hf e r W) :
    ∃ A : Scalar.{v,u,t,w,max u w} F (FundamentalGroup.map r o) f l, Nonempty (A.Trivial W) := by
  obtain ⟨A, sec⟩ := F.source_of_slides op hf hl ext h
  have Hlin := F.linear_system ρ R op cv
  have hk : ∀ i j y, y ∈ V i → y ∈ V j → ∀ v : (ε).toLinearMap.ker,
      (ε).toLinearMap (F.linear ρ R i j y v.val) = 0 := by
    intro i j y _ _ v
    have hv : (ε).toRingHom v.val = 0 := v.property
    change (ε).toRingHom (ρ (F.change i j y) * v.val) = 0
    rw [map_mul,hv,mul_zero]
  exact ⟨A.atlas hf Hlin hk, A.trivial hf Hlin hk sec⟩

end
end Quadrisecants.Trace.BasedFrame
