module

public import WildKnot.Window
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

@[expose] public section
namespace WildKnot.Slides
open Set Topology unitInterval CategoryTheory CategoryTheory.Limits
noncomputable section

variable {X : Type} [TopologicalSpace X] (a : C(X,Angle)) (A : Set X)

/-- The part of the pullback cover above height zero. -/
abbrev Above (a : C(X,Angle)) := {p : X × ℝ // 0 < p.2 ∧ (p.2 : Angle) = a p.1}

def subspace (a : C(X,Angle)) (A : Set X) : Set (Above a) :=
  {p | 2 < p.val.2 ∨ p.val.1 ∈ A}

def pair : TopPair := TopPair.ofSubset (X := TopCat.of (Above a)) (subspace a A)

abbrev H (n : ℕ) := (pair a A).singularHomology (ModuleCat.of ℚ ℚ) n

theorem coe_nat (m : ℕ) : ((m : ℝ) : Angle) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,AddCircle.coe_add,ih,zero_add]
    simp

def shift (m : ℕ) : C(Above a,Above a) where
  toFun p := ⟨(p.val.1,p.val.2 + m),add_pos_of_pos_of_nonneg p.property.1 (Nat.cast_nonneg _),by
    rw [AddCircle.coe_add,coe_nat,add_zero,p.property.2]⟩
  continuous_toFun := by fun_prop

theorem shift_mem (m : ℕ) : MapsTo (shift a m) (subspace a A) (subspace a A) := by
  rintro p (hp|hp)
  · exact Or.inl (hp.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  exact Or.inr hp

def shiftPair (m : ℕ) : pair a A ⟶ pair a A :=
  TopPair.ofSubsetMap (TopCat.ofHom (shift a m)) (shift_mem a A m)

abbrev q (n : ℕ) : H a A n ⟶ H a A n :=
  TopPair.singularHomologyMap (shiftPair a A 1) (ModuleCat.of ℚ ℚ) n

theorem shiftPair_zero : shiftPair a A 0 = 𝟙 (pair a A) := by
  have h : (TopCat.ofHom (shift a 0) : TopCat.of (Above a) ⟶ TopCat.of (Above a)) = 𝟙 _ := by
    ext x : 1
    apply Subtype.ext
    change (x.val.1,x.val.2 + ((0:ℕ):ℝ)) = x.val
    simp
  unfold shiftPair
  simp only [h,TopPair.ofSubsetMap_id]
  rfl

/-- A motion of the base with a continuous real height change, including
the initial shift by m. Nonnegative displacement makes it a motion of
the positive half cover and preserves the upper cutoff. -/
structure Slide (m : ℕ) where
  move : C(I × X,X)
  delta : C(I × X,ℝ)
  cover : ∀ t x, a (move (t,x)) = a x + (delta (t,x) : Angle)
  start : ∀ x, move (0,x) = x
  initial : ∀ x, delta (0,x) = m
  above : ∀ t x, 0 ≤ delta (t,x)
  preserve : ∀ t x, x ∈ A → move (t,x) ∈ A
  finish : ∀ x, 2 ≤ delta (1,x) ∨ move (1,x) ∈ A

namespace Slide

variable {a A} {m : ℕ} (S : Slide a A m)

def lift : C(I × Above a,Above a) where
  toFun p := ⟨(S.move (p.1,p.2.val.1),p.2.val.2 + S.delta (p.1,p.2.val.1)),
    add_pos_of_pos_of_nonneg p.2.property.1 (S.above _ _),by
      rw [AddCircle.coe_add,p.2.property.2,S.cover]⟩
  continuous_toFun := by fun_prop

theorem start_lift (p : Above a) : S.lift (0,p) = shift a m p := by
  apply Subtype.ext
  change (S.move (0,p.val.1), p.val.2 + S.delta (0,p.val.1)) = _
  rw [S.start,S.initial]
  rfl

theorem preserve_lift (t : I) (p : Above a) (hp : p ∈ subspace a A) :
    S.lift (t,p) ∈ subspace a A := by
  rcases hp with h|h
  · exact Or.inl (h.trans_le (le_add_of_nonneg_right (S.above _ _)))
  exact Or.inr (S.preserve _ _ h)

def last : C(Above a,Above a) :=
  ⟨fun p => S.lift (1,p),S.lift.continuous.comp (continuous_const.prodMk continuous_id)⟩

theorem last_mem (p : Above a) : S.last p ∈ subspace a A := by
  rcases S.finish p.val.1 with h|h
  · exact Or.inl (h.trans_lt (lt_add_of_pos_left _ p.property.1))
  exact Or.inr h

def homotopy : (shift a m).Homotopy S.last :=
  ⟨S.lift, S.start_lift, fun _ => rfl⟩

def lastPair : pair a A ⟶ pair a A :=
  TopPair.ofSubsetMap (TopCat.ofHom S.last) (B := subspace a A) (B' := subspace a A)
    (fun p _ => S.last_mem p)

def pairHomotopy : TopPair.Homotopy (shiftPair a A m) S.lastPair :=
  TopPair.ofSubsetHomotopy (X := TopCat.of (Above a)) (Y := TopCat.of (Above a))
    (B := subspace a A) (B' := subspace a A)
    (g₀ := TopCat.ofHom (shift a m)) (g₁ := TopCat.ofHom S.last)
    S.homotopy S.preserve_lift

include S in
theorem homology_zero (n : ℕ) :
    TopPair.singularHomologyMap (shiftPair a A m) (ModuleCat.of ℚ ℚ) n = 0 := by
  rw [S.pairHomotopy.congr_singularHomologyMap]
  let g : C(Above a, ↥(subspace a A)) :=
    ⟨fun p => ⟨S.last p,S.last_mem p⟩,S.last.continuous.subtype_mk _⟩
  apply TopPair.singularHomologyMap_eq_zero_of_fac _ _ (TopCat.ofHom g) _ _
  ext x : 1
  exact (TopPair.ofSubsetMap_fst_apply (TopCat.ofHom S.last) (B := subspace a A)
    (B' := subspace a A) (fun p _ => S.last_mem p) x).symm

theorem acyclic (S₀ : Slide a A 0) (n : ℕ) : IsZero (H a A n) := by
  have h := S₀.homology_zero n
  rw [shiftPair_zero,TopPair.singularHomologyMap_id] at h
  exact (IsZero.iff_id_eq_zero _).mpr h

theorem shift_zero (S₁ : Slide a A 1) (n : ℕ) : q a A n = 0 :=
  S₁.homology_zero n

end Slide

/-- The cover obtained by pulling the real line back along the angle 2r x. -/
def scaled (r : ℕ) (x : C(X,Angle)) : C(X,Angle) :=
  ⟨fun p => (2*r) • x p, x.continuous.nsmul _⟩

theorem cast_mul (m : ℕ) (y : ℝ) : (((m : ℝ) * y : ℝ) : Angle) = m • (y : Angle) := by
  rw [← nsmul_eq_mul,AddCircle.coe_nsmul]

theorem cast_twice (y : ℝ) : ((2 * y : ℝ) : Angle) = (2 : ℕ) • (y : Angle) := by
  simpa using cast_mul 2 y

/-! ## A short piece of the track
The time interval T and the collar J may be any two convex subsets of ℝ
with a common time b. This covers both endpoint collars without reversal.
The track coordinates are the parameters (p,s) of the embedding. -/
namespace Track

variable {P : Type} [TopologicalSpace P] {T J : Set ℝ}

def collar (P : Type) (T J : Set ℝ) : Set (P × ↥T) := {v | v.2.val ∈ J}

def base (P : Type) [TopologicalSpace P] (hT : Convex ℝ T) (b : T) :
    C(I × (P × ↥T),P × ↥T) where
  toFun p := (p.2.1, ⟨(1-p.1.val) • p.2.2.val + p.1.val • b.val,
    hT p.2.2.property b.property (sub_nonneg.mpr p.1.property.2) p.1.property.1
      (sub_add_cancel _ _)⟩)
  continuous_toFun := by fun_prop

variable (hT : Convex ℝ T) (hJ : Convex ℝ J) (b : T) (hb : b.val ∈ J)

@[simp] theorem base_start (v : P × ↥T) : base P hT b (0,v) = v := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  simp [base]

@[simp] theorem base_end (v : P × ↥T) : base P hT b (1,v) = (v.1,b) := by
  refine Prod.ext rfl ?_
  apply Subtype.ext
  simp [base]

include hJ hb in
theorem base_collar (t : I) (v : P × ↥T) (hv : v ∈ collar P T J) :
    base P hT b (t,v) ∈ collar P T J :=
  hJ hv hb (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

/-- Ambient height is independent of time. -/
def constantTime (x : C(P,Angle)) (T : Set ℝ) : C(P × ↥T,Angle) :=
  ⟨fun v => x v.1,x.continuous.comp continuous_fst⟩

def ambient (hJ : Convex ℝ J) (hb : b.val ∈ J) (r : ℕ) (x : C(P,Angle)) :
    Slide (scaled r (constantTime x T)) (collar P T J) 0 where
  move := base P hT b
  delta := 0
  cover t v := by
    change _ = _ + ((0 : ℝ) : Angle)
    rw [AddCircle.coe_zero,add_zero]
    rfl
  start := base_start hT b
  initial _ := by simp
  above _ _ := le_rfl
  preserve := base_collar hT hJ b hb
  finish v := Or.inr (by rw [base_end]; exact hb)

include hT hJ b hb in
theorem ambient_acyclic (r : ℕ) (x : C(P,Angle)) (n : ℕ) :
    IsZero (H (scaled r (constantTime x T)) (collar P T J) n) :=
  (ambient hT b hJ hb r x).acyclic n

/-- Before doubling the winding, the track of each point lies within
half a turn of each of its other positions. -/
def Short (r : ℕ) (x : C(P × ↥T,Angle)) : Prop :=
  ∀ (p : P) (u v : T), dist (r • x (p,u)) (r • x (p,v)) < 1/2

variable (r : ℕ) (x : C(P × ↥T,Angle)) (hs : Short r x)

def changeAngle : C(I × (P × ↥T),Angle) :=
  ⟨fun p => r • x (base P hT b p) - r • x p.2,
    ((x.continuous.comp (base P hT b).continuous).nsmul _).sub
      ((x.continuous.comp continuous_snd).nsmul _)⟩

include hs in
theorem change_small (p : I × (P × ↥T)) :
    ‖changeAngle hT b r x p‖ < 1/2 := by
  have h := hs p.2.1 (base P hT b p).2 p.2.2
  rw [dist_eq_norm] at h
  exact h

/-- The initial upward translation pays for the possible drop along the track. -/
def motion (hs : Short r x) : C(I × (P × ↥T),ℝ) where
  toFun p := 1 + 2 * Window.diff (changeAngle hT b r x p)
  continuous_toFun := by
    apply continuous_const.add
    apply continuous_const.mul
    exact continuous_iff_continuousAt.mpr fun p =>
      (Window.diff_cont (change_small hT b r x hs p)).comp_of_eq
        (changeAngle hT b r x).continuous.continuousAt rfl

def slide (hJ : Convex ℝ J) (hb : b.val ∈ J) (hs : Short r x) :
    Slide (scaled r x) (collar P T J) 1 where
  move := base P hT b
  delta := motion hT b r x hs
  cover t v := by
    change (2*r) • x (base P hT b (t,v)) = (2*r) • x v +
      ((1 + 2 * Window.diff (r • x (base P hT b (t,v)) - r • x v) : ℝ) : Angle)
    rw [AddCircle.coe_add,show ((1 : ℝ) : Angle) = 0 by simp,zero_add,
      cast_twice,Window.diff_coe,smul_sub,smul_smul,smul_smul,add_sub_cancel]
  start := base_start hT b
  initial v := by
    have c : changeAngle hT b r x (0,v) = 0 := by
      change r • x (base P hT b (0,v)) - r • x v = 0
      rw [base_start,sub_self]
    have z : Window.diff (changeAngle hT b r x (0,v)) = 0 := by
      rw [← abs_eq_zero,Window.diff_norm,c,norm_zero]
    change 1 + 2 * Window.diff (changeAngle hT b r x (0,v)) = ((1 : ℕ) : ℝ)
    simp [z]
  above t v := by
    have h := change_small hT b r x hs (t,v)
    rw [← Window.diff_norm,abs_lt] at h
    change 0 ≤ 1 + 2 * Window.diff (changeAngle hT b r x (t,v))
    linarith [h.1]
  preserve := base_collar hT hJ b hb
  finish v := Or.inr (by rw [base_end]; exact hb)

include hT hJ b hb hs in
theorem shift_zero (n : ℕ) : q (scaled r x) (collar P T J) n = 0 :=
  (slide hT b r x hJ hb hs).shift_zero n

end Track

/-! ## A full turn inside a tube
The space P may be the open transverse disk times an auxiliary factor for
the ambient calculation, or just the auxiliary factor for the knot. -/
namespace Tube

variable {P : Type} [TopologicalSpace P]

def turn (P : Type) [TopologicalSpace P] : C(I × (Angle × P),Angle × P) where
  toFun v := (v.2.1 + (v.1.val : Angle),v.2.2)
  continuous_toFun := (continuous_snd.fst.add ((AddCircle.continuous_mk' _).comp
    (continuous_subtypeVal.comp continuous_fst))).prodMk continuous_snd.snd

@[simp] theorem turn_start (p : Angle × P) : turn P (0,p) = p := by
  change (p.1+((0:ℝ):Angle),p.2) = p
  simp

@[simp] theorem turn_end (p : Angle × P) : turn P (1,p) = p := by
  change (p.1+((1:ℝ):Angle),p.2) = p
  rw [show ((1:ℝ) : Angle) = 0 by simp,add_zero]

def first (P : Type) [TopologicalSpace P] : C(Angle × P,Angle) :=
  ⟨Prod.fst,continuous_fst⟩

theorem cast_scale (r : ℕ) (y : ℝ) :
    ((2 * (r:ℝ) * y : ℝ) : Angle) = (2*r) • (y : Angle) := by
  simpa using cast_mul (2*r) y

def ambient (P : Type) [TopologicalSpace P] (r : ℕ) (hr : 0 < r) :
    Slide (scaled r (first P)) ∅ 0 where
  move := turn P
  delta := ⟨fun p => 2 * (r:ℝ) * p.1.val,by fun_prop⟩
  cover t p := by
    change (2*r) • (p.1 + (t.val : Angle)) =
      (2*r) • p.1 + ((2 * (r:ℝ) * t.val : ℝ) : Angle)
    rw [cast_scale,smul_add]
  start := turn_start
  initial p := by simp
  above t p := mul_nonneg (by positivity) t.property.1
  preserve _ _ h := h.elim
  finish p := by
    left
    change 2 ≤ 2 * (r:ℝ) * (1:ℝ)
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith

theorem ambient_acyclic (P : Type) [TopologicalSpace P] (r : ℕ) (hr : 0 < r) (n : ℕ) :
    IsZero (H (scaled r (first P)) ∅ n) :=
  (ambient P r hr).acyclic n

/-- The actual tube angle of a parametrized knot, close to its parameter. -/
def Close (r : ℕ) (x : C(Angle × P,Angle)) : Prop :=
  ∀ p, dist (x p) p.1 < 1 / (4 * (r : ℝ))

variable (r : ℕ) (x : C(Angle × P, Angle))

theorem close_half (hr : 0 < r) (hx : Close r x) (p : Angle × P) : ‖x p - p.1‖ < 1/2 := by
  have h : (1:ℝ) ≤ r := by exact_mod_cast hr
  rw [← dist_eq_norm]
  refine (hx p).trans ?_
  rw [div_lt_div_iff₀] <;> linarith

def error (hr : 0 < r) (hx : Close r x) : C(Angle × P,ℝ) :=
  ⟨fun p => 2 * (r:ℝ) * Window.diff (x p - p.1),
    continuous_const.mul (continuous_iff_continuousAt.mpr fun p =>
      (Window.diff_cont (close_half r x hr hx p)).comp_of_eq
        (x.continuous.sub continuous_fst).continuousAt rfl)⟩

theorem error_angle (hr : 0 < r) (hx : Close r x) (p : Angle × P) :
    (error r x hr hx p : Angle) = scaled r x p - (2*r) • p.1 := by
  change ((2 * (r:ℝ) * Window.diff (x p - p.1) : ℝ) : Angle) =
    (2*r) • x p - (2*r) • p.1
  rw [cast_scale,Window.diff_coe,smul_sub]

theorem error_small (hr : 0 < r) (hx : Close r x) (p : Angle × P) :
    |error r x hr hx p| < 1/2 := by
  have h := hx p
  rw [lt_div_iff₀ (by positivity)] at h
  change |2 * (r:ℝ) * Window.diff (x p - p.1)| < 1/2
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * (r:ℝ)),Window.diff_norm,← dist_eq_norm]
  linarith

def motion (hr : 0 < r) (hx : Close r x) : C(I × (Angle × P),ℝ) where
  toFun v := 1 + 2 * (r:ℝ) * v.1.val + error r x hr hx (turn P v) - error r x hr hx v.2
  continuous_toFun := by fun_prop

def slide (hr : 0 < r) (hx : Close r x) : Slide (scaled r x) ∅ 1 where
  move := turn P
  delta := motion r x hr hx
  cover t p := by
    change _ = _ + ((1 + 2 * (r:ℝ) * t.val + error r x hr hx (turn P (t,p)) -
      error r x hr hx p : ℝ) : Angle)
    rw [AddCircle.coe_sub,AddCircle.coe_add,AddCircle.coe_add,show ((1:ℝ) : Angle) = 0 by simp,
      zero_add,cast_scale,error_angle,error_angle,
      show (turn P (t,p)).1 = p.1 + (t.val : Angle) from rfl,smul_add]
    abel
  start := turn_start
  initial p := by
    change 1 + 2 * (r:ℝ) * (0:ℝ) + error r x hr hx (turn P (0,p)) -
      error r x hr hx p = ((1:ℕ) : ℝ)
    simp
  above t p := by
    change 0 ≤ 1 + 2 * (r:ℝ) * t.val + error r x hr hx (turn P (t,p)) - error r x hr hx p
    have h := (abs_lt.mp (error_small r x hr hx p)).2
    have h' := (abs_lt.mp (error_small r x hr hx (turn P (t,p)))).1
    linarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2 * r) t.property.1]
  preserve _ _ h := h.elim
  finish p := by
    left
    change 2 ≤ 1 + 2 * (r:ℝ) * (1:ℝ) + error r x hr hx (turn P (1,p)) - error r x hr hx p
    rw [turn_end]
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    linarith

theorem shift_zero (hr : 0 < r) (hx : Close r x) (n : ℕ) : q (scaled r x) ∅ n = 0 :=
  (slide r x hr hx).shift_zero n

end Tube

end
end WildKnot.Slides
