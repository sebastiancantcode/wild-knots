import Quadrisecants.PolygonGroupWalk
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! The straight path interpretation respects every elementary move. -/

namespace Quadrisecants.PolygonGroup
open Set Path.Homotopic.Quotient
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  {x y z : U}

def Edge.path (h : Edge x y) : Path x y where
  toFun t := ⟨Path.segment x.val y.val t,
    h (by rw [← Path.range_segment]; exact mem_range_self t)⟩
  continuous_toFun := (Path.segment x.val y.val).continuous.subtype_mk _
  source' := Subtype.ext (Path.segment x.val y.val).source
  target' := Subtype.ext (Path.segment x.val y.val).target

theorem Edge.stays (h : Edge x y) (cv : Convex ℝ V) (hx : x.val ∈ V) (hy : y.val ∈ V)
    (t : unitInterval) : (h.path t).val ∈ V := by
  apply cv.segment_subset hx hy
  rw [← Path.range_segment]
  exact mem_range_self t

theorem eq_of_convex (cv : Convex ℝ V) (sub : V ⊆ U) (p q : Path x y)
    (hp : ∀ t, (p t).val ∈ V) (hq : ∀ t, (q t).val ∈ V) :
    Path.Homotopic.Quotient.mk p = .mk q := by
  have hx : x.val ∈ V := p.source ▸ hp 0
  have hy : y.val ∈ V := p.target ▸ hp 1
  let _ := cv.contractibleSpace ⟨x.val, hx⟩
  let lift (r : Path x y) (hr : ∀ t, (r t).val ∈ V) :
      Path (⟨x.val, hx⟩ : V) (⟨y.val, hy⟩ : V) :=
    { toFun := fun t => ⟨(r t).val, hr t⟩
      continuous_toFun := (continuous_subtype_val.comp r.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (Subtype.val : U → E) r.source)
      target' := Subtype.ext (congrArg (Subtype.val : U → E) r.target) }
  exact Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
      (ContinuousMap.inclusion sub))

theorem compose_of_convex (cv : Convex ℝ V) (sub : V ⊆ U) (hx : x.val ∈ V)
    (hy : y.val ∈ V) (hz : z.val ∈ V) (h : Edge x y) (k : Edge y z)
    (p : Path x z) (hp : ∀ t, (p t).val ∈ V) :
    Path.Homotopic.Quotient.mk (h.path.trans k.path) = .mk p := by
  apply eq_of_convex cv sub _ _ _ hp
  intro t
  have ht := mem_range_self (f := h.path.trans k.path) t
  rw [Path.trans_range] at ht
  rcases ht with ⟨u, e⟩ | ⟨u, e⟩
  · rw [← e]
    exact h.stays cv hx hy u
  · rw [← e]
    exact k.stays cv hy hz u

def Walk.realize : {x y : U} → Walk x y → Path.Homotopic.Quotient x y
  | _, _, .nil x => .refl x
  | _, _, .edge h => .mk h.path
  | _, _, .trans p q => p.realize.trans q.realize

theorem Moves.sound {p q : Walk x y} (h : Moves p q) : p.realize = q.realize := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | join _ _ h k => exact congrArg₂ Path.Homotopic.Quotient.trans h k
  | nil_trans p => exact refl_trans _
  | trans_nil p => exact trans_refl _
  | assoc p q r => exact trans_assoc _ _ _
  | stationary x =>
    exact eq_of_convex (convex_singleton x.val) (singleton_subset_iff.mpr x.property)
      (Edge.refl x).path (Path.refl x)
      ((Edge.refl x).stays (convex_singleton x.val) (mem_singleton _) (mem_singleton _)) (fun _ => rfl)
  | @backtrack x y h =>
    exact compose_of_convex (convex_segment x.val y.val) h (left_mem_segment ..)
      (right_mem_segment ..) (left_mem_segment ..) h h.symm (Path.refl x)
      (fun _ => left_mem_segment ..)
  | @triangle x y z h k l t =>
    let V := convexHull ℝ {x.val, y.val, z.val}
    have cv : Convex ℝ V := convex_convexHull _ _
    have hx : x.val ∈ V := subset_convexHull ℝ _ (by simp)
    have hy : y.val ∈ V := subset_convexHull ℝ _ (by simp)
    have hz : z.val ∈ V := subset_convexHull ℝ _ (by simp)
    exact compose_of_convex cv t hx hy hz h k l.path (l.stays cv hx hz)

namespace Class

def realize (p : Class x y) : Path.Homotopic.Quotient x y :=
  Quotient.liftOn p Walk.realize (fun _ _ h => Moves.sound h)

@[simp] theorem realize_mk (p : Walk x y) : (mk p).realize = p.realize := rfl

@[simp] theorem realize_nil (x : U) : (nil x).realize = .refl x := rfl

@[simp] theorem realize_edge (h : Edge x y) : (edge h).realize = .mk h.path := rfl

@[simp] theorem realize_trans (p : Class x y) (q : Class y z) :
    (p.trans q).realize = p.realize.trans q.realize := by
  induction p using Class.induction with | step p =>
  induction q using Class.induction with | step q =>
  rfl

end Class
end
end Quadrisecants.PolygonGroup
