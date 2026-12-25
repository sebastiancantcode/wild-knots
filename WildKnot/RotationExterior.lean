module

public import WildKnot.Exterior
public import WildKnot.Rotation
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Product

@[expose] public section

/-!
# Twisted first homology of the round two-component complement

Use the two circle coordinates of the actual complement to define the
character of each loop. The deformation retraction fixes the basepoint.
Consequently two loops with the same two winding numbers are homotopic.
Rotating once in the meridional coordinate gives a central element whose
character is t. It contracts the twisted bar complex.
-/

namespace WildKnot.Standard

open unitInterval MulOpposite
noncomputable section

/-- Chronological concatenation, matching the right action of a covering group. -/
abbrev Loops {X : Type} [TopologicalSpace X] (x : X) := (FundamentalGroup X x)ᵐᵒᵖ

variable {X : Type} [TopologicalSpace X] {x : X}

def loopClass (p : Path x x) : Loops x :=
  op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))

theorem loopClass_onto : Function.Surjective (@loopClass X _ x) := by
  intro g
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.unop)
  exact ⟨p, congrArg (fun q => op (FundamentalGroup.fromPath q)) hp⟩

def winding (f : C(X,Angle)) (g : Loops x) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.map f x g.unop)

theorem winding_mul (f : C(X,Angle)) (g h : Loops x) :
    winding f (g*h) = winding f g + winding f h := by
  simp only [winding, AddCircle.windingNumber, unop_mul, map_mul]
  rw [add_comm]
  rfl

theorem winding_one (f : C(X,Angle)) : winding f (1 : Loops x) = 0 := by
  simpa using (winding_mul f (1 : Loops x) 1).symm

theorem winding_lift (f : C(X,Angle)) (p : Path x x) (a : C(I,ℝ))
    (h : ∀ t, (a t : Angle) = f (p t)) :
    (winding f (loopClass p) : ℝ) = a 1 - a 0 := by
  change (AddCircle.windingNumber (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (p.map f.continuous))) : ℝ) = _
  exact (AddCircle.windingNumber_eq_div (p.map f.continuous) a (funext h)).trans (div_one _)

theorem winding_homotopic (f : C(X,Angle)) (p q : Path x x)
    (h : winding f (loopClass p) = winding f (loopClass q)) :
    (p.map f.continuous).Homotopic (q.map f.continuous) := by
  have eq := (AddCircle.windingNumberIso (f x)).injective (Multiplicative.toAdd.injective h)
  exact Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath eq)

def aroundAxis : C(Exterior, Angle) :=
  Placement.param.toContinuousMap.comp (ContinuousMap.fst.comp angles)

def aroundCore : C(Exterior, Angle) :=
  Placement.param.toContinuousMap.comp (ContinuousMap.snd.comp angles)

def position : C(Angle × Angle, Exterior) where
  toFun u := torus (Placement.param.symm u.1, Placement.param.symm u.2)
  continuous_toFun := by fun_prop

@[simp] theorem aroundAxis_position (u : Angle × Angle) : aroundAxis (position u) = u.1 := by
  change Placement.param (angles (torus (_, _))).1 = _
  rw [angles_torus]
  exact Placement.param.apply_symm_apply _

@[simp] theorem aroundCore_position (u : Angle × Angle) : aroundCore (position u) = u.2 := by
  change Placement.param (angles (torus (_, _))).2 = _
  rw [angles_torus]
  exact Placement.param.apply_symm_apply _

@[simp] theorem position_angles (p : Exterior) :
    position (aroundAxis p, aroundCore p) = torus (angles p) := by
  change torus (Placement.param.symm (Placement.param (angles p).1),
    Placement.param.symm (Placement.param (angles p).2)) = _
  rw [Placement.param.symm_apply_apply,Placement.param.symm_apply_apply]

def base : Exterior := position (0,0)

theorem base_eq : base = position (aroundAxis base, aroundCore base) := by
  unfold base
  rw [aroundAxis_position,aroundCore_position]

def pairLoop (p : Path base base) :=
  (p.map aroundAxis.continuous).prod (p.map aroundCore.continuous)

def onTorus (p : Path base base) : Path base base :=
  ((pairLoop p).map position.continuous).cast base_eq base_eq

def toTorus (p : Path base base) : p.Homotopy (onTorus p) where
  toFun u := move (u.1,p u.2)
  continuous_toFun := by fun_prop
  map_zero_left _ := move_zero _
  map_one_left t := (move_one _).trans (position_angles (p t)).symm
  prop' t u hu := by
    change move (t,p u) = p u
    rcases hu with hu|hu
    · rw [hu,p.source]
      exact move_fixes t _
    · rw [Set.mem_singleton_iff.mp hu,p.target]
      exact move_fixes t _

theorem loop_ext {g h : Loops base}
    (ha : winding aroundAxis g = winding aroundAxis h)
    (hb : winding aroundCore g = winding aroundCore h) : g = h := by
  obtain ⟨p,rfl⟩ := loopClass_onto g
  obtain ⟨q,rfl⟩ := loopClass_onto h
  obtain ⟨A⟩ := winding_homotopic aroundAxis p q ha
  obtain ⟨B⟩ := winding_homotopic aroundCore p q hb
  have H : (onTorus p).Homotopy (onTorus q) :=
    ((Path.Homotopic.prodHomotopy A B).map position).pathCast base_eq base_eq
  have hpq : p.Homotopic q := ⟨(toTorus p).trans (H.trans (toTorus q).symm)⟩
  exact congrArg (fun s => op (FundamentalGroup.fromPath s))
    (Path.Homotopic.Quotient.eq.mpr hpq)

theorem loop_comm (g h : Loops base) : g*h = h*g := by
  apply loop_ext <;> rw [winding_mul,winding_mul,add_comm]

theorem exterior_pathConnected : PathConnectedSpace Exterior := by
  have h (p : Exterior) : Joined p (torus (angles p)) := ⟨deformation.toHomotopy.evalAt p⟩
  refine ⟨⟨base⟩, fun p q => (h p).trans (Joined.trans ?_ (h q).symm)⟩
  exact (PathConnectedSpace.joined (angles p) (angles q)).map torus.continuous

def rotate (i j : ℤ) : Path base base where
  toFun t := position (((i • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle))
  continuous_toFun := by fun_prop
  source' := by simp [base]
  target' := by
    have h (n : ℤ) : ((n • (1 : ℝ) : ℝ) : Angle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨n,rfl⟩
    change position (((i • (1:ℝ) : ℝ) : Angle), ((j • (1:ℝ) : ℝ) : Angle)) = _
    rw [h,h]
    rfl

@[simp] theorem rotated_axis (i j : ℤ) :
    winding aroundAxis (loopClass (rotate i j)) = i := by
  have h := winding_lift aroundAxis (rotate i j) ⟨fun t => i • t.val, by fun_prop⟩
    (fun t => (aroundAxis_position (((i • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle))).symm)
  apply Int.cast_injective (α := ℝ)
  simpa using h

@[simp] theorem rotated_core (i j : ℤ) :
    winding aroundCore (loopClass (rotate i j)) = j := by
  have h := winding_lift aroundCore (rotate i j) ⟨fun t => j • t.val, by fun_prop⟩
    (fun t => (aroundCore_position (((i • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle))).symm)
  apply Int.cast_injective (α := ℝ)
  simpa using h

/-- Both winding numbers recover the entire fundamental group, including
the identification of a particular pair of geometric generators. -/
def classify : Loops base ≃* Multiplicative (ℤ × ℤ) where
  toFun g := Multiplicative.ofAdd (winding aroundAxis g,winding aroundCore g)
  invFun n := loopClass (rotate n.toAdd.1 n.toAdd.2)
  left_inv _ := loop_ext (rotated_axis _ _) (rotated_core _ _)
  right_inv n := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (rotated_axis _ _) (rotated_core _ _)
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    exact Prod.ext (winding_mul _ _ _) (winding_mul _ _ _)

/-- The meridian of the original circle. The angular coordinate about
the vertical axis stays fixed. -/
def meridian : Loops base := loopClass (rotate 0 1)

/-- The zero longitude of the original circle. -/
def longitude : Loops base := loopClass (rotate 1 0)

/-- Rank-one local coefficients on a space with two preferred circle maps. -/
def character (x : X) (a b : C(X,Angle)) {T S : Coeff} (ht : T ≠ 0) (hs : S ≠ 0) :
    Loops x →* Coeff where
  toFun g := T ^ winding b g * S ^ winding a g
  map_one' := by simp [winding_one]
  map_mul' g h := by
    rw [winding_mul,winding_mul,zpow_add₀ ht,zpow_add₀ hs]
    ring

def system {T S : Coeff} (ht : T ≠ 0) (hs : S ≠ 0) : Fox.System (Loops base) 1 where
  act j _ := j
  act_id _ := rfl
  act_mul _ _ _ := rfl
  χ := character base aroundAxis aroundCore ht hs

variable {T S : Coeff} (ht : T ≠ 0) (hs : S ≠ 0)

@[simp] theorem χ_meridian : (system ht hs).χ meridian = T := by
  change T ^ winding aroundCore meridian * S ^ winding aroundAxis meridian = T
  simp [meridian]

@[simp] theorem χ_longitude : (system ht hs).χ longitude = S := by
  change T ^ winding aroundCore longitude * S ^ winding aroundAxis longitude = S
  simp [longitude]

/-- Twisting by any nontrivial character gives a contraction through degree one. -/
def contract (hn : T ≠ 1 ∨ S ≠ 1) : Fox.System.Contracted (system ht hs).bar := by
  by_cases h : T = 1
  · exact (system ht hs).contract longitude (fun g => loop_comm g longitude) (fun _ => rfl)
      (by rw [χ_longitude]; exact hn.resolve_left (not_not.mpr h))
  · exact (system ht hs).contract meridian (fun g => loop_comm g meridian) (fun _ => rfl)
      (by rw [χ_meridian]; exact h)

abbrev roundSystem (r : ℕ) := system t_ne (s_ne r)

def roundContract (r : ℕ) : Fox.System.Contracted (roundSystem r).bar :=
  contract t_ne (s_ne r) (.inl Torus.meridian)

theorem round_vanish (r : ℕ) : Subsingleton (roundSystem r).bar.H₁ :=
  (roundContract r).acyclic

theorem reciprocal_vanish (r : ℕ) :
    Subsingleton (system (inv_ne_zero t_ne) (inv_ne_zero (s_ne r))).bar.H₁ :=
  (contract _ _ (.inl (inv_ne_one.mpr Torus.meridian))).acyclic

end
end WildKnot.Standard
