module

public import WildKnot.PathBarClaspQuotient
public import WildKnot.RotationExterior

@[expose] public section

/-!
# The angular part of the lifted character

The winding of a closed path is independent of the route to its base point.
Angular multiplication multiplies that winding by the degree. Thus the
second multiplier upstairs is the degree-th power of the one downstairs.
-/

namespace WildKnot
open unitInterval
noncomputable section

namespace PathBar
variable {X : Type} [TopologicalSpace X] {b x y z : X} (f : C(X,Angle))

theorem real_lift (p : Path x y) {u : ℝ} (h : (u : Angle) = f x) :
    ∃ v : ℝ, ∃ a : Path u v, ∀ t, (a t : Angle) = f (p t) := by
  let c := AddCircle.isCoveringMap_coe (1 : ℝ)
  let q := (p.map f.continuous).toContinuousMap
  have hs : q 0 = (u : Angle) := (p.map f.continuous).source.trans h.symm
  let a := c.liftPath q u hs
  exact ⟨a 1,⟨a,c.liftPath_zero _ _ _,rfl⟩,fun t =>
    congrFun (c.liftPath_lifts q u hs) t⟩

theorem concat_lift {u v w : ℝ} {a : Path u v} {d : Path v w}
    {p : Path x y} {q : Path y z}
    (ha : ∀ t, (a t : Angle) = f (p t)) (hd : ∀ t, (d t : Angle) = f (q t)) :
    ∀ t, ((a.trans d) t : Angle) = f ((p.trans q) t) := by
  intro t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact ha _
  · exact hd _

/-- Changing the base point along a path preserves angular winding. -/
theorem winding_close (R : Routes b) (q : Path x x) :
    Standard.winding f (R.close q) = Standard.winding f (Standard.loopClass q) := by
  let p := R.go x
  let u := Clasp.Cyclic.realRep (f b)
  obtain ⟨v,a,ha⟩ := real_lift f p (u := u) (Clasp.Cyclic.coe_realRep _)
  have hv : (v : Angle) = f x := by simpa using ha 1
  obtain ⟨w,d,hd⟩ := real_lift f q hv
  have hw : (w : Angle) = f x := by simpa using hd 1
  let c : Path w (u + (w-v)) :=
    { toFun := fun t => a.symm t + (w-v)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hc (t : I) : (c t : Angle) = f (p.symm t) := by
    change ((a (unitInterval.symm t) + (w-v) : ℝ) : Angle) = f (p (unitInterval.symm t))
    rw [AddCircle.coe_add,AddCircle.coe_sub,hw,hv,sub_self,add_zero,ha]
  have he : R.close q = Standard.loopClass ((p.trans q).trans p.symm) := by
    unfold Standard.loopClass
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl
  apply Int.cast_injective (α := ℝ)
  rw [he,Standard.winding_lift f _ ((a.trans d).trans c).toContinuousMap
    (concat_lift f (concat_lift f ha hd) hc),Standard.winding_lift f _ d.toContinuousMap hd]
  change (a.trans d |>.trans c) 1 - (a.trans d |>.trans c) 0 = d 1 - d 0
  rw [Path.target,Path.source,Path.target,Path.source,add_sub_cancel_left]

end PathBar

namespace Clasp.Cyclic
variable (r : ℕ) [NeZero r]

def upperAngle : C(Upstairs r,Angle) := ⟨fun x => x.val.1,continuous_subtypeVal.fst⟩

theorem winding_projection {b : Complement} {y : Upstairs r}
    (R : PathBar.Routes b) (q : Path y y) :
    winding (R.close (q.map (projection r).continuous)) =
      (r : ℤ) * Standard.winding (upperAngle r) (Standard.loopClass q) := by
  change Standard.winding angle _ = _
  rw [PathBar.winding_close]
  obtain ⟨v,a,ha⟩ := PathBar.real_lift (upperAngle r) q (coe_realRep _)
  let c : C(I,ℝ) := ⟨fun t => r • a t,by fun_prop⟩
  have hc (t : I) : (c t : Angle) = angle ((q.map (projection r).continuous) t) := by
    change ((r • a t : ℝ) : Angle) = r • upperAngle r (q t)
    rw [AddCircle.coe_nsmul,ha]
  apply Int.cast_injective (α := ℝ)
  rw [Standard.winding_lift _ _ c hc,Int.cast_mul,Int.cast_natCast,
    Standard.winding_lift _ _ a.toContinuousMap ha]
  change r • a 1 - r • a 0 = (r : ℝ) * (a 1 - a 0)
  rw [← smul_sub,nsmul_eq_mul]

end Clasp.Cyclic

namespace Clasp.Epimorphism
open PathBar Fox Cyclic
variable (P : Epimorphism) (r : ℕ) [NeZero r] (rev : Bool)

/-- Physical meridional exponent with signs reversed relative to the diagram. -/
def meridian {x y : Upstairs r} (q : Path x y) : ℤ :=
  -Link.exponent false (P.f (P.routes.close (q.map (projection r).continuous)))

theorem character_formula (g : Loops P.base) :
    (P.localSystem r rev).χ g =
      signed rev t ^ Link.exponent false (P.f g) *
      signed rev (s 1) ^ Link.exponent true (P.f g) := by
  change (diagram r rev).χ (P.f g) = _
  obtain ⟨u,hu⟩ := (show Function.Surjective Link.word from Quotient.mk_surjective) (P.f g)
  rw [← hu,Link.exponent_word,Link.exponent_word]
  exact character_count (Presentation.t_ne_signed rev) (Presentation.s_ne_signed rev) u

theorem invert_sign (a : Coeff) (m : ℤ) : signed rev a ^ m = signed (!rev) a ^ (-m) := by
  cases rev <;> simp [signed,zpow_neg]

omit [NeZero r] in
theorem degree_power : signed rev (s 1) ^ r = signed rev (s r) := by
  cases rev <;> simp [signed,s,inv_pow]

/-- On any upstairs loop the second exponent is the actual winding about
the axis of that solid torus. The effective multiplier there is s(r). -/
theorem transport_loop {y : Upstairs r} (q : Path y y) :
    Total.transport (projection r) P.routes (P.localSystem r rev).χ q =
      signed (!rev) t ^ P.meridian r q *
      signed (!rev) (s r) ^ Standard.winding (upperAngle r) (Standard.loopClass q) := by
  rw [Total.transport,P.character_formula,P.calibrated,winding_projection]
  unfold meridian
  rw [invert_sign rev t,invert_sign rev (s 1),neg_neg,zpow_mul,zpow_natCast,degree_power]

end Clasp.Epimorphism
end
end WildKnot
