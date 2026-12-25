module

public import WildKnot.FramingClasp
public import WildKnot.ClaspQuotient

@[expose] public section

/-!
# Coefficients on the preferred inner torus of the cyclic lift

In the diagram convention the core exponent on the chosen meridian is
positive and the seam exponent on an increasing turn is negative. We
compute the scalar of the lifted singular system on each loop in the
parametrized inner boundary. It splits into the two coordinate windings.
-/

namespace WildKnot.Clasp.Wall

open TubeLift TubeLift.Framing Fox Topology unitInterval
open Standard (Loops loopClass winding winding_lift push push_commute)
noncomputable section

variable (r : ℕ) [NeZero r]

/-- The actual framed inclusion into the cyclically lifted core complement. -/
def border : C(Boundary,Cyclic.Upstairs r) where
  toFun p := ⟨tube.lift r ((framing r).change p.val),
    cover_off tube (framed (tube.lift r) (tube.embeds (NeZero.pos r))
      ((r:ℤ) * twistNumber) p).property (NeZero.pos r)⟩
  continuous_toFun := by fun_prop

def projected : C(Boundary,Complement) := (Cyclic.projection r).comp (border r)

theorem projected_mark : projected r mark = Fiber.base :=
  (congrArg (down tube (NeZero.pos r))
    (framed_mark (tube.lift r) (tube.embeds (NeZero.pos r)) ((r:ℤ) * twistNumber))).trans
    (down_foot tube (NeZero.pos r))

theorem projected_push (g : Loops mark) :
    (coreCharacter (push (projected r) (projected_mark r) g)).toAdd = winding across g := by
  have h := push_commute (framed_mark (tube.lift r) (tube.embeds (NeZero.pos r))
    ((r:ℤ) * twistNumber)) (down_foot tube (NeZero.pos r)) (projected_mark r) (fun _ => rfl)
  have e : push (projected r) (projected_mark r) = (projectLoops tube (NeZero.pos r)).comp
      (after (tube.lift r) (tube.embeds (NeZero.pos r)) ((r:ℤ) * twistNumber)) := h.symm
  let χ : Loops Fiber.base →* Multiplicative ℤ := coreCharacter
  change (χ (push (projected r) (projected_mark r) g)).toAdd = _
  rw [e]
  exact preferred_lifts (NeZero.pos r) g

private theorem exponent_push {b : Complement} {f : C(Boundary,Complement)}
    (hb : f mark = b) (p : Path mark mark) :
    Link.exponent false (grid.atlas.hom (f mark) (loopClass (p.map f.continuous))) =
      Link.exponent false (grid.atlas.hom b (push f hb (loopClass p))) := by
  subst b
  rfl

/-- The meridional exponent in the simultaneous reversal convention
of Epimorphism.meridian. -/
theorem border_meridian (p : Path mark mark) :
    epi.meridian r (p.map (border r).continuous) = -winding across (loopClass p) := by
  change -Link.exponent false (grid.atlas.hom epi.base
    (epi.routes.close (p.map (projected r).continuous))) = _
  rw [close_exponent,exponent_push (projected_mark r)]
  exact congrArg Neg.neg (projected_push r (loopClass p))

/-- The real correction to the first angle is single valued on the boundary. -/
def phaseCorrection : C(Boundary,ℝ) where
  toFun p := tube.F (Lift.cover r ((framing r).change p.val)) / (r:ℝ)
  continuous_toFun := by unfold Lift.cover; fun_prop

theorem border_angle (p : Boundary) :
    Cyclic.upperAngle r (border r p) = along p + (phaseCorrection r p : Angle) := by
  have h : along p = p.val.1 := by
    obtain ⟨u,rfl⟩ := parameter.surjective p
    exact congrArg Prod.fst (parameter.symm_apply_apply u)
  change ((framing r).change p.val).1 + (phaseCorrection r p : Angle) = _
  rw [(framing r).first,h]

theorem border_winding (p : Path mark mark) :
    winding (Cyclic.upperAngle r) (loopClass (p.map (border r).continuous)) =
      winding along (loopClass p) := by
  obtain ⟨v,a,ha⟩ := PathBar.real_lift along p (Cyclic.coe_realRep _)
  let d := phaseCorrection r
  let b : C(I,ℝ) := ⟨fun t => a t + d (p t),by fun_prop⟩
  have hb (t : I) : (b t : Angle) =
      Cyclic.upperAngle r ((p.map (border r).continuous) t) := by
    change ((a t + d (p t) : ℝ) : Angle) = Cyclic.upperAngle r (border r (p t))
    rw [border_angle,AddCircle.coe_add,ha]
  apply Int.cast_injective (α := ℝ)
  rw [winding_lift _ _ b hb,winding_lift _ _ a.toContinuousMap ha]
  change (a 1 + d (p 1)) - (a 0 + d (p 0)) = a 1 - a 0
  rw [p.target,p.source,add_sub_add_right_eq_sub]

/-- The two exponents from the epimorphism, restricted to the preferred
inner torus. In particular the meridional exponent of its longitude vanishes. -/
theorem border_transport (rev : Bool) (p : Path mark mark) :
    PathBar.Total.transport (Cyclic.projection r) epi.routes (epi.localSystem r rev).χ
      (p.map (border r).continuous) =
        signed rev t ^ winding across (loopClass p) *
        signed (!rev) (s r) ^ winding along (loopClass p) := by
  rw [epi.transport_loop,border_meridian,border_winding,← Epimorphism.invert_sign]

private theorem return_label {X : Type} [TopologicalSpace X] {x y b : X}
    (R : PathBar.Routes b) (p : Path x y) : R.close p * R.close p.symm = 1 := by
  rw [← R.close_trans,R.close_eq (Path.Homotopic.trans_symm p)]
  unfold PathBar.Routes.close
  rw [Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.trans_symm]
  rfl

private theorem transport_return {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x y : Y} {b : X} (f : C(Y,X)) (R : PathBar.Routes b) (χ : Loops b →* Coeff)
    (u : Path x y) (p : Path y y) :
    PathBar.Total.transport f R χ ((u.trans p).trans u.symm) =
      PathBar.Total.transport f R χ p := by
  unfold PathBar.Total.transport
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,R.close_trans,R.close_trans,
    map_mul,map_mul,mul_right_comm,← map_mul,return_label,map_one,one_mul]

/-- A computation on marked loops suffices for every starting point. -/
theorem transport_extension (f : C(Boundary,Cyclic.Upstairs r)) (rev : Bool)
    (h : ∀ p : Path mark mark,
      PathBar.Total.transport (Cyclic.projection r) epi.routes (epi.localSystem r rev).χ
        (p.map f.continuous) =
          signed rev t ^ winding across (loopClass p) *
          signed (!rev) (s r) ^ winding along (loopClass p))
    {x : Boundary} (p : Path x x) :
    PathBar.Total.transport (Cyclic.projection r) epi.routes (epi.localSystem r rev).χ
      (p.map f.continuous) =
        signed rev t ^ winding across (loopClass p) *
        signed (!rev) (s r) ^ winding along (loopClass p) := by
  let : PathConnectedSpace Boundary := parameter.pathConnectedSpace
  let R := PathBar.routes mark
  let u := R.go x
  have hc : R.close p = loopClass ((u.trans p).trans u.symm) := by
    rw [Standard.loopClass,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl
  have he := h ((u.trans p).trans u.symm)
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,transport_return,← hc,
    PathBar.winding_close,PathBar.winding_close] at he
  exact he

/-- The same formula holds regardless of the initial point on the torus. -/
theorem border_transport_all (rev : Bool) {x : Boundary} (p : Path x x) :
    PathBar.Total.transport (Cyclic.projection r) epi.routes (epi.localSystem r rev).χ
      (p.map (border r).continuous) =
        signed rev t ^ winding across (loopClass p) *
        signed (!rev) (s r) ^ winding along (loopClass p) :=
  transport_extension r (border r) rev (border_transport r rev) p

theorem signed_axis_ne (r : ℕ) (rev : Bool) : signed rev (s r) ≠ 0 := by
  cases rev
  · exact s_ne _
  · exact inv_ne_zero (s_ne _)

def boundarySystem (rev : Bool) : Surface.System Boundary where
  chart := parameter.symm
  base := mark
  routes := @PathBar.routes Boundary _ parameter.pathConnectedSpace mark
  transport := {
    act j _ := j
    act_id _ := rfl
    act_mul _ _ _ := rfl
    χ := Standard.character mark along across (Standard.signed_ne rev) (signed_axis_ne r (!rev)) }
  loop := meridian
  nontrivial := by
    change signed rev t ^ winding across meridian * signed (!rev) (s r) ^ winding along meridian ≠ 1
    rw [meridian,slope_across,slope_along,zpow_one,zpow_zero,mul_one]
    exact Standard.signed_nontrivial _

theorem system_agrees (rev : Bool) {x : Boundary} (p : Path x x) :
    PathBar.Total.transport (Cyclic.projection r) epi.routes (epi.localSystem r rev).χ
        (p.map (border r).continuous) =
      (boundarySystem r rev).transport.χ ((boundarySystem r rev).routes.close p) := by
  rw [border_transport_all]
  change _ = signed rev t ^ winding across ((boundarySystem r rev).routes.close p) *
    signed (!rev) (s r) ^ winding along ((boundarySystem r rev).routes.close p)
  rw [PathBar.winding_close,PathBar.winding_close]

/-- The ordinary twisted singular chains on this parametrized cut torus
meet the acyclicity requirement of the block comparison. -/
def boundaryModel (rev : Bool) : MV.TorusModel r (boundarySystem r rev).singular :=
  (boundarySystem r rev).model r

end
end WildKnot.Clasp.Wall
