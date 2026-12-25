module

public import WildKnot.BoundedTorusBand
public import WildKnot.PathBarAmbient

@[expose] public section

/-!
# Bounded angular covers of the actual overlaps
-/

namespace WildKnot.Clasp.Ambient
open Set TubeLift TubeLift.Collar Energy
noncomputable section

variable (i : ℕ) (j : Fin (i+2))

def axisInChart : C(Solid,Angle) :=
  ⟨fun x => AngularAxis.standard.angle ((stage i j).chart x),
    continuous_iff_continuousAt.mpr fun x =>
      (AngularAxis.standard.continuousAt (stage_inside i j (mem_range_self x))).comp
        (stage i j).chart.continuous.continuousAt⟩

def bandGoodCover : GoodCover (phases.comp (bandInclusion i j)) :=
  goodCover (stage i j) _ (axisInChart i j) fun x =>
    congrArg AngularAxis.standard.angle (chart_unpack (stage i j) (band_in _) x).symm

end
end WildKnot.Clasp.Ambient
