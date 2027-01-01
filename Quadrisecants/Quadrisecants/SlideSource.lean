import Quadrisecants.SlideRegion
import Quadrisecants.SlideOriginMap
import Quadrisecants.TailAtlas

/-! A slide in the larger space kills the corresponding based word.
This yields a scalar lift with an origin on the whole smaller preimage. -/

namespace Quadrisecants.Trace.BasedFrame
open Set Projective SupportDrop Rank Slides
noncomputable section

universe u v t
variable {X : Type u} {Y : Type v} {ι : Type t} {Z T : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace T]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    {o : Y} {V : ι → Set Y} (F : BasedFrame o V) {f : X → Y}
    {W : Set Y} {e : C(Y,Z)} {r : C(Y,T)}

local notation "G" => FundamentalGroup Y o

/-- The scalar test descends along the map into the complement of the tail. -/
def Extends (o : Y) (e : C(Y,Z)) (l : FundamentalGroup Y o → ℚ) : Prop :=
  ∃ χ : FundamentalGroup Z (e o) →* Multiplicative ℚ,
    ∀ g, l g = (χ (FundamentalGroup.map e o g)).toAdd

omit [LocallyPathConnectedSpace Y] in
theorem Extends.vanish {l : G → ℚ} (h : Extends o e l) {g : G}
    (hg : FundamentalGroup.map e o g = 1) : l g = 0 := by
  obtain ⟨χ,eq⟩ := h
  rw [eq,hg,map_one]
  rfl

local notation "H" => FundamentalGroup T (r o)
local notation "R" => MonoidAlgebra ℚ H
local notation "ε" => (augmentation (k := ℚ) (P := H))
local notation "ρ" => (MonoidHom.comp (MonoidAlgebra.of ℚ H) (FundamentalGroup.map r o))

theorem source_of_slides (op : ∀ i, IsOpen (V i)) (hf : Continuous f)
    {l : G → ℚ} (hl : Crossed (1 : G →* ℚ) l) (ext : Extends o e l)
    (h : Opposite hf e r W) :
    ∃ A : Source.{u,v,t,_,0,t} f V (F.linear ρ R) (ε).toLinearMap (F.offset l),
      A.SectionOn W := by
  obtain ⟨D,L,oD,oL,cv,hw,a,b⟩ := h
  obtain ⟨s,hs⟩ := F.scalar_origin hf op oD hl (fun x p i =>
    ext.vanish (F.slideWord_map_eq_one hf e a x p i))
  obtain ⟨σ,hσ⟩ := F.linear_origin (FundamentalGroup.map r o) hf op oL
    (F.slideWord_map_eq_one hf r b)
  exact F.tail_source (FundamentalGroup.map r o) op hf hl oD oL cv hw s hs σ hσ

end
end Quadrisecants.Trace.BasedFrame
