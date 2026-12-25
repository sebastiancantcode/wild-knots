module

public import WildKnot.BerryRound

@[expose] public section

/-!
# A family with adapted quarter-circle cuts

The second coordinate in the complex plane is unchanged by the
deformation. On a quadrant it has one sign. An antipodal pair would
have to lie on the real axis, where the quadrant contains only one point.
-/

namespace WildKnot.Berry.Round
open Topology unitInterval Set Real
noncomputable section

def fan (x z : Circle) : Vector :=
  (((min z.val.re 0 - x.val.re * max z.val.re 0 : ℝ) : ℂ) + z.val.im * Complex.I,
    -x.val.im * max z.val.re 0)

@[simp] theorem fan_im (x z : Circle) : (fan x z).1.im = z.val.im := by simp [fan]

theorem real_axis (z : Circle) (hz : z.val.im = 0) : z.val.re = 1 ∨ z.val.re = -1 := by
  have h := unit_sq z
  rw [hz] at h
  have he : (z.val.re - 1) * (z.val.re + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp he with h|h
  · exact .inl (by linarith)
  · exact .inr (by linarith)

theorem fan_ne (x z : Circle) : fan x z ≠ 0 := by
  intro he
  have hi : z.val.im = 0 := by rw [← fan_im x z,he]; rfl
  have h₁ : min z.val.re 0 - x.val.re * max z.val.re 0 = 0 := by
    simpa [fan] using congrArg (fun p : Vector => p.1.re) he
  have h₂ : -x.val.im * max z.val.re 0 = 0 := congrArg Prod.snd he
  rcases real_axis z hi with h|h
  · norm_num [h] at h₁ h₂
    exact Circle.coe_ne_zero x (Complex.ext h₁ h₂)
  · norm_num [h] at h₁

def family : C(Circle,Pairs) where
  toFun x := (⟨fan x,by unfold fan; fun_prop⟩,0)
  continuous_toFun := by
    let f : C(Circle × Circle, Vector) := ⟨fun p => fan p.1 p.2,by unfold fan; fun_prop⟩
    exact f.curry.continuous.prodMk continuous_const

theorem free_family (x : Circle) : free (family x) := by
  rintro ⟨z,hz⟩
  exact fan_ne x z hz

@[simp] theorem family_difference (x : Circle) (u : I) :
    difference (family x) u = fan x (turn u) := sub_zero _

theorem fan_adjacent (x z w : Circle)
    (hi : 0 ≤ z.val.im*w.val.im) (hr : 0 ≤ z.val.re*w.val.re) :
    Adjacent (fan x z) (fan x w) := by
  refine ⟨fan_ne _ _,fan_ne _ _,?_⟩
  rintro ⟨a,ha,he⟩
  have him : w.val.im = -a*z.val.im := by
    simpa [Complex.smul_im] using congrArg (fun v : Vector => v.1.im) he
  have hz : z.val.im = 0 := by
    by_contra hn
    rw [him] at hi
    nlinarith [mul_pos ha (sq_pos_of_ne_zero hn)]
  have hw : w.val.im = 0 := by rw [him,hz,mul_zero]
  have hr' : z.val.re = w.val.re := by
    rcases real_axis z hz with h|h <;> rcases real_axis w hw with h'|h' <;> nlinarith
  have ew : w = z := Circle.ext (Complex.ext hr'.symm (hw.trans hz.symm))
  subst w
  have hx : Adjacent (fan x z) (fan x z) :=
    adjacent_of_dist (by rw [dist_self]; exact norm_pos_iff.mpr (fan_ne x z))
  exact hx.2.2 ⟨a,ha,he⟩

theorem trig (u : I) :
    (turn u).val.re = cos (2*π*u.val) ∧ (turn u).val.im = sin (2*π*u.val) := by
  have h : (turn u).val = (Circle.exp (2*π*u.val)).val := by
    change (Placement.param.symm (u.val : Angle)).val = _
    rw [show Placement.param.symm (u.val : Angle) = AddCircle.toCircle (u.val : Angle)
      from AddCircle.homeomorphCircle_apply _ _,AddCircle.toCircle_apply_mk,div_one]
  rw [h,Circle.coe_exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl,rfl⟩

def quarter : I := ⟨1/4,by constructor <;> norm_num⟩
def half : I := ⟨1/2,by constructor <;> norm_num⟩
def threeQuarter : I := ⟨3/4,by constructor <;> norm_num⟩

theorem upper (u : I) (hu : u ≤ half) : 0 ≤ (turn u).val.im := by
  rw [(trig u).2]
  change u.val ≤ 1/2 at hu
  exact sin_nonneg_of_mem_Icc ⟨mul_nonneg (by positivity) u.property.1,by nlinarith [pi_pos]⟩

theorem lower (u : I) (hu : half ≤ u) : (turn u).val.im ≤ 0 := by
  rw [(trig u).2]
  change 1/2 ≤ u.val at hu
  have h : 0 ≤ sin (2*π - 2*π*u.val) := sin_nonneg_of_mem_Icc
    ⟨by nlinarith [pi_pos,u.property.2], by nlinarith [pi_pos]⟩
  rw [sin_two_pi_sub] at h
  linarith

theorem first (u : I) (hu : u ≤ quarter) : 0 ≤ (turn u).val.re := by
  rw [(trig u).1]
  change u.val ≤ 1/4 at hu
  apply cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [pi_pos,u.property.1]

theorem middle (u : I) (ha : quarter ≤ u) (hb : u ≤ threeQuarter) :
    (turn u).val.re ≤ 0 := by
  rw [(trig u).1]
  change 1/4 ≤ u.val at ha
  change u.val ≤ 3/4 at hb
  apply cos_nonpos_of_pi_div_two_le_of_le <;> nlinarith [pi_pos]

theorem last (u : I) (hu : threeQuarter ≤ u) : 0 ≤ (turn u).val.re := by
  rw [(trig u).1,← cos_two_pi_sub]
  change 3/4 ≤ u.val at hu
  apply cos_nonneg_of_mem_Icc
  constructor <;> nlinarith [pi_pos,u.property.2]

def cuts : List C(Circle,I) :=
  [ContinuousMap.const _ quarter,ContinuousMap.const _ half,ContinuousMap.const _ threeQuarter]

theorem adapted : AdaptedCuts family cuts := by
  have ha : (0 : I) ≤ quarter := quarter.property.1
  have hb : quarter ≤ half := by change (1:ℝ)/4 ≤ 1/2; norm_num
  have hc : half ≤ threeQuarter := by change (1:ℝ)/2 ≤ 3/4; norm_num
  have hd : threeQuarter ≤ (1 : I) := threeQuarter.property.2
  intro x
  change [0,quarter,half,threeQuarter,1].IsChain (Adapted (family x))
  simp only [List.isChain_cons_cons,List.isChain_singleton,and_true,Adapted,
    ha,hb,hc,hd,true_and,family_difference]
  refine ⟨?_,?_,?_,?_⟩
  · intro u hu v hv
    exact fan_adjacent _ _ _ (mul_nonneg (upper _ (hu.2.trans hb)) (upper _ (hv.2.trans hb)))
      (mul_nonneg (first _ hu.2) (first _ hv.2))
  · intro u hu v hv
    exact fan_adjacent _ _ _ (mul_nonneg (upper _ hu.2) (upper _ hv.2))
      (mul_nonneg_of_nonpos_of_nonpos (middle _ hu.1 (hu.2.trans hc)) (middle _ hv.1 (hv.2.trans hc)))
  · intro u hu v hv
    exact fan_adjacent _ _ _ (mul_nonneg_of_nonpos_of_nonpos (lower _ hu.1) (lower _ hv.1))
      (mul_nonneg_of_nonpos_of_nonpos (middle _ (hb.trans hu.1) hu.2) (middle _ (hb.trans hv.1) hv.2))
  · intro u hu v hv
    exact fan_adjacent _ _ _
      (mul_nonneg_of_nonpos_of_nonpos (lower _ (hc.trans hu.1)) (lower _ (hc.trans hv.1)))
      (mul_nonneg (last _ hu.1) (last _ hv.1))

theorem pole_eq (x : Circle) : fan x (turn 0) = pole x := by
  norm_num [fan,pole,(trig 0).1,(trig 0).2]

theorem north_eq (x : Circle) : fan x (turn quarter) = north := by
  have h : 2*π*quarter.val = π/2 := by unfold quarter; dsimp; ring
  norm_num [fan,north,(trig quarter).1,(trig quarter).2,h]

theorem west_eq (x : Circle) : fan x (turn half) = west := by
  have h : 2*π*half.val = π := by unfold half; dsimp; ring
  norm_num [fan,west,(trig half).1,(trig half).2,h]

theorem south_eq (x : Circle) : fan x (turn threeQuarter) = south := by
  have h : 2*π*threeQuarter.val = π/2 + π := by unfold threeQuarter; dsimp; ring
  norm_num [fan,south,(trig threeQuarter).1,(trig threeQuarter).2,h,
    sin_add_pi,cos_add_pi]

theorem samples (x : Circle) : adaptedValue family cuts x = amplitude [pole x,north,west,south] := by
  change amplitude ([0,quarter,half,threeQuarter,1].map (difference (family x))) = _
  simp only [List.map_cons,List.map_nil,family_difference,turn_end,pole_eq,north_eq,west_eq,south_eq]
  exact amplitude_close (pole x) [north,west,south]

def fan_homotopy : (familyAngle family free_family).Homotopy (-Placement.param.toContinuousMap) :=
  (adapted_homotopy family free_family cuts adapted).cast rfl (by
    apply ContinuousMap.ext
    intro x
    change argument (adaptedValue family cuts x) = -Placement.param x
    rw [samples,phase_four])

end
end WildKnot.Berry.Round
