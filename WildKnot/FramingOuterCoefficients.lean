module

public import WildKnot.FramingOuter
public import WildKnot.FramingCoefficients
public import WildKnot.PathBarCoefficients

@[expose] public section

/-!
# Matching coefficients at both ends of a lifted layer

The outer meridian has the same signed exponent as the preferred inner
meridian. Hence the outer and inner inclusions give identical transports
on all closed paths in the parameter torus. This yields chain comparisons
in both directions, with the diagonal factors chosen along spokes.
-/

namespace WildKnot.Clasp.Wall.Outer

open TubeLift TubeLift.Framing Fox Collar
open Standard (Loops loopClass winding winding_lift push push_commute)
noncomputable section

variable (r : ℕ) (a : ℝ) (ha : 3/4 ≤ a ∧ a ≤ 1)

/-- The outer inclusion at any radius between the layer cutoff and its boundary. -/
def outer : C(Boundary,Cyclic.Upstairs r) where
  toFun p := ⟨atRadius a (admissible a ha) p,(incl a ha (boundaryCover r p)).property⟩
  continuous_toFun := by fun_prop

theorem projects [NeZero r] (p : Boundary) :
    Cyclic.projection r (outer r a ha p) = incl a ha (boundaryCover r p) := rfl

theorem projected_exponent (g : Loops mark) :
    (exponent a ha (project r g)).toAdd = winding across g := by
  conv_lhs => rw [generators g]
  rw [map_mul,map_zpow,map_zpow,project_longitude,project_meridian,map_mul,map_zpow,map_zpow,
    map_pow,toAdd_mul,toAdd_zpow,toAdd_zpow,toAdd_pow,exponent_longitude,exponent_meridian,
    smul_zero,smul_zero,zero_add,zsmul_one,Int.cast_id]

private theorem push_exponent (f : C(Boundary,Complement)) {y : Complement}
    (h : f mark = y) (p : Path mark mark) :
    Link.exponent false (grid.atlas.hom (f mark) (loopClass (p.map f.continuous))) =
      Link.exponent false (grid.atlas.hom y (push f h (loopClass p))) := by
  subst y
  rfl

variable [NeZero r]

theorem outer_meridian (p : Path mark mark) :
    epi.meridian r (p.map (outer r a ha).continuous) = -winding across (loopClass p) := by
  let f := (Cyclic.projection r).comp (outer r a ha)
  have h : f mark = incl a ha mark := congrArg (incl a ha) (boundaryCover_mark r)
  have e : (push (incl a ha) rfl).comp (project r) = push f h :=
    push_commute (boundaryCover_mark r) rfl h (fun _ => rfl)
  change -Link.exponent false (grid.atlas.hom epi.base
    (epi.routes.close (p.map f.continuous))) = _
  rw [close_exponent,push_exponent _ h,← e]
  exact congrArg Neg.neg (projected_exponent r a ha (loopClass p))

omit [NeZero r] in
theorem outer_winding (p : Path mark mark) :
    winding (Cyclic.upperAngle r) (loopClass (p.map (outer r a ha).continuous)) =
      winding along (loopClass p) := by
  obtain ⟨v,d,hd⟩ := PathBar.real_lift along p (Cyclic.coe_realRep _)
  have h (x : Boundary) : along x = x.val.1 := by
    obtain ⟨u,rfl⟩ := parameter.surjective x
    exact congrArg Prod.fst (parameter.symm_apply_apply u)
  apply Int.cast_injective (α := ℝ)
  rw [winding_lift _ _ d.toContinuousMap (fun t => (hd t).trans (h _)),
    winding_lift _ _ d.toContinuousMap hd]

theorem outer_transport (rev : Bool) {x : Boundary} (p : Path x x) :
    PathBar.Total.transport (Cyclic.projection r) epi.routes (epi.localSystem r rev).χ
      (p.map (outer r a ha).continuous) =
        signed rev t ^ winding across (loopClass p) *
        signed (!rev) (s r) ^ winding along (loopClass p) := by
  refine transport_extension r _ rev ?_ p
  intro q
  rw [epi.transport_loop,outer_meridian,outer_winding,← Epimorphism.invert_sign]

theorem matching (rev : Bool) : PathBar.Total.Agree
    ((Cyclic.projection r).comp (outer r a ha)) epi.routes (epi.localSystem r rev).χ
    ((Cyclic.projection r).comp (border r)) epi.routes (epi.localSystem r rev).χ :=
  fun _ q => (outer_transport r a ha rev q).trans (border_transport_all r rev q).symm

/-- A chain comparison between the ordinary lifted local systems at the two ends. -/
def comparison (rev : Bool) : Comparison
    (PathBar.Total.complex ((Cyclic.projection r).comp (outer r a ha)) epi.routes
      (epi.localSystem r rev).χ)
    (PathBar.Total.complex ((Cyclic.projection r).comp (border r)) epi.routes
      (epi.localSystem r rev).χ) where
  forward := (matching r a ha rev).map
  backward := (matching r a ha rev).symm.map
  left := (matching r a ha rev).into.homotopy
  right := (matching r a ha rev).symm.into.homotopy

end
end WildKnot.Clasp.Wall.Outer
