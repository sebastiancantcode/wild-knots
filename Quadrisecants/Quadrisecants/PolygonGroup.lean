import Quadrisecants.PolygonGroupSystem
import Quadrisecants.PolygonGroupMap

/-!
# Polygonal paths model the fundamental groupoid of an open set

For an open subset of any real normed space, realization identifies
classes of finite edge words modulo elementary moves with homotopy
classes of paths relative to their endpoints. The loop isomorphism
commutes with every inclusion. No global connectedness is needed.
-/

namespace Quadrisecants.PolygonGroup
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  {x y : U}

theorem moves_iff (op : IsOpen U) (p q : Walk x y) :
    Moves p q ↔ p.realize = q.realize :=
  ⟨Moves.sound, fun h => Class.eq.mp (Class.injective op h)⟩

def Class.equiv (op : IsOpen U) (x y : U) : Class x y ≃ Path.Homotopic.Quotient x y :=
  Equiv.ofBijective Class.realize ⟨Class.injective op, Class.surjective op⟩

@[simp] theorem Class.equiv_apply (op : IsOpen U) (p : Class x y) :
    Class.equiv op x y p = p.realize := rfl

theorem Class.equiv_natural (op : IsOpen U) (ov : IsOpen V) (i : U ⊆ V)
    (p : Class x y) : Class.equiv ov _ _ (p.map i) =
      (Class.equiv op x y p).map (ContinuousMap.inclusion i) :=
  p.realize_map i

def loopHom (x : U) : Class x x →* FundamentalGroup U x where
  toFun p := FundamentalGroup.fromPath p.realize
  map_one' := rfl
  map_mul' p q := congrArg FundamentalGroup.fromPath (q.realize_trans p)

def loopEquiv (op : IsOpen U) (x : U) : Class x x ≃* FundamentalGroup U x :=
  MulEquiv.ofBijective (loopHom x) (by
    constructor
    · intro p q h
      exact Class.injective op (congrArg FundamentalGroup.toPath h)
    · intro g
      obtain ⟨p,hp⟩ := Class.surjective op (FundamentalGroup.toPath g)
      exact ⟨p, congrArg FundamentalGroup.fromPath hp⟩)

@[simp] theorem loopEquiv_apply (op : IsOpen U) (p : Class x x) :
    loopEquiv op x p = FundamentalGroup.fromPath p.realize := rfl

theorem loopEquiv_natural (op : IsOpen U) (ov : IsOpen V) (i : U ⊆ V)
    (p : Class x x) : loopEquiv ov _ (loopMap i x p) =
      FundamentalGroup.map (ContinuousMap.inclusion i) x (loopEquiv op x p) :=
  congrArg FundamentalGroup.fromPath (p.realize_map i)

end
end Quadrisecants.PolygonGroup
