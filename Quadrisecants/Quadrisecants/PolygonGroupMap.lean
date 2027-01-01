import Quadrisecants.PolygonGroupPath

/-! Inclusions preserve edges, all elementary moves, and realization. -/

namespace Quadrisecants.PolygonGroup
open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  (i : U ⊆ V) {x y z : U}

theorem Edge.mono (h : Edge x y) : Edge (inclusion i x) (inclusion i y) :=
  Subset.trans h i

theorem Triangle.mono (h : Triangle x y z) :
    Triangle (inclusion i x) (inclusion i y) (inclusion i z) :=
  Subset.trans h i

def Walk.map (i : U ⊆ V) : {x y : U} → Walk x y → Walk (inclusion i x) (inclusion i y)
  | _, _, .nil x => .nil (inclusion i x)
  | _, _, .edge h => .edge (h.mono i)
  | _, _, .trans p q => (p.map i).trans (q.map i)

theorem Moves.map {p q : Walk x y} (h : Moves p q) : Moves (p.map i) (q.map i) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | join _ _ h k => exact h.join k
  | nil_trans p => exact .nil_trans (p.map i)
  | trans_nil p => exact .trans_nil (p.map i)
  | assoc p q r => exact .assoc (p.map i) (q.map i) (r.map i)
  | stationary x => exact .stationary (inclusion i x)
  | backtrack h => exact .backtrack (h.mono i)
  | triangle h k l t => exact .triangle (h.mono i) (k.mono i) (l.mono i) (t.mono i)

omit [NormedSpace ℝ E] in
private theorem path_map_trans (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) :
    (p.trans q).map (ContinuousMap.inclusion i) =
      (p.map (ContinuousMap.inclusion i)).trans (q.map (ContinuousMap.inclusion i)) := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  exact congrArg Path.Homotopic.Quotient.mk (p.map_trans q (ContinuousMap.inclusion i).continuous)

theorem Walk.realize_map (p : Walk x y) :
    (p.map i).realize = p.realize.map (ContinuousMap.inclusion i) := by
  induction p with
  | nil => rfl
  | edge => rfl
  | trans p q hp hq =>
    exact (congrArg₂ Path.Homotopic.Quotient.trans hp hq).trans
      (path_map_trans i p.realize q.realize).symm

namespace Class

def map (p : Class x y) : Class (inclusion i x) (inclusion i y) :=
  Quotient.liftOn p (fun p => mk (Walk.map i p)) (fun _ _ h => eq.mpr (Moves.map i h))

@[simp] theorem map_mk (p : Walk x y) : (mk p).map i = mk (p.map i) := rfl

@[simp] theorem map_edge (h : Edge x y) : (edge h).map i = edge (h.mono i) := rfl

@[simp] theorem map_nil (x : U) : (nil x).map i = nil (inclusion i x) := rfl

@[simp] theorem map_trans (p : Class x y) (q : Class y z) :
    (p.trans q).map i = (p.map i).trans (q.map i) := by
  induction p using Class.induction with | step p =>
  induction q using Class.induction with | step q =>
  rfl

theorem realize_map (p : Class x y) :
    (p.map i).realize = p.realize.map (ContinuousMap.inclusion i) := by
  induction p using Class.induction with | step p =>
  exact p.realize_map i

end Class

def loopMap (x : U) : Class x x →* Class (inclusion i x) (inclusion i x) where
  toFun := Class.map i
  map_one' := rfl
  map_mul' p q := Class.map_trans i q p

end
end Quadrisecants.PolygonGroup
