module

public import WildKnot.BoundedTorusIntermediate
public import WildKnot.PathBarAmbient

@[expose] public section

/-!
# The intermediate region of an open layer

The compression of an open layer is homotopic to the identity and factors
through a finite union of balls. This region has a bounded angular cover
even though the original open layer need not admit such a cover directly.
-/

namespace WildKnot
open TubeLift TubeLift.Collar Energy
noncomputable section

namespace TubeLift.Collar
variable {s t : Stage} (h : Tucked s t) (p : C(↥(openLayer s t),Target))

def intermediate : Intermediate p (intoOpen h) := by
  let : CompactSpace ↥(layer s t) := isCompact_iff_compactSpace.mp (layer_compact s t)
  exact Intermediate.ofCompact p (intoOpen h) (open_layer s t)

def compress : C(↥(openLayer s t),↥(intermediate h p).V) :=
  (intermediate h p).through.comp (ontoClosed h)

def compression :
    (ContinuousMap.id ↥(openLayer s t)).Homotopy
      ((ContinuousMap.inclusion (intermediate h p).sub).comp (compress h p)) :=
  homOpen h
end TubeLift.Collar

namespace Clasp.Ambient
variable (i : ℕ) (j : Fin (i+1))

def regionIntermediate :
    Intermediate (phases.comp (regionInclusion i j)) (intoOpen ((run i).tucked j)) :=
  intermediate _ _

def regionCompression : C(↥(region i j),↥(regionIntermediate i j).V) :=
  compress _ _

def regionHomotopy : (ContinuousMap.id ↥(region i j)).Homotopy
    ((ContinuousMap.inclusion (regionIntermediate i j).sub).comp (regionCompression i j)) :=
  homOpen ((run i).tucked j)

end Clasp.Ambient
end
end WildKnot
