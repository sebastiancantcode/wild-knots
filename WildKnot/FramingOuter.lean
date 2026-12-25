module

public import WildKnot.FramingClasp
public import WildKnot.TubeLiftPatternOpen

@[expose] public section

/-!
# The exponent on the outer torus

Use the meridian at angular coordinate zero. Its wall coordinate X is
50. On the lower half of this meridian it crosses the five levels
−20, −10, 0, 10, 20 with successive exponent changes 1, 1, 1, −1, −1.
The signed sum is one. The longitude at the marked point avoids every
wall carrying a nonzero first exponent.
-/

namespace WildKnot.Clasp.Wall.Outer

open Fox unitInterval Topology Filter TubeLift TubeLift.Framing
noncomputable section

/-- The value of a unit upward step. -/
def stepAt (a y : ℝ) : ℤ := if y < a then 0 else 1

def count (y : ℝ) : ℤ :=
  stepAt (-20) y + stepAt (-10) y + stepAt 0 y - stepAt 10 y - stepAt 20 y

def level (a y : ℝ) : ℤ := if y = a then 1 else 0

def jump (y : ℝ) : ℤ :=
  level (-20) y + level (-10) y + level 0 y - level 10 y - level 20 y

theorem step_near (a y : ℝ) :
    ∀ᶠ z in 𝓝 y, stepAt a z - stepAt a y = if z - y < 0 then -level a y else 0 := by
  rcases lt_trichotomy y a with h|rfl|h
  · filter_upwards [gt_mem_nhds h] with z hz
    simp [stepAt,level,h,h.ne,hz]
  · exact Eventually.of_forall (fun z => by
      simp [stepAt,level,sub_neg]
      split <;> simp)
  · filter_upwards [lt_mem_nhds h] with z hz
    simp [stepAt,level,h.not_gt,h.ne',hz.not_gt]

theorem count_near (y : ℝ) :
    ∀ᶠ z in 𝓝 y, count z - count y = if z - y < 0 then -jump y else 0 := by
  filter_upwards [step_near (-20) y,step_near (-10) y,step_near 0 y,
    step_near 10 y,step_near 20 y] with z h₁ h₂ h₃ h₄ h₅
  unfold count jump
  split <;> rename_i h <;> simp only [h,ite_true,ite_false] at * <;> omega

private theorem exponent_branch (P : Prop) [Decidable P] (g : Link) :
    Link.exponent false (if P then g else 1) = if P then Link.exponent false g else 0 := by
  split <;> simp

private theorem horizontal (y z : ℝ) (b : Bool) :
    Link.exponent false (jumps Wall.horizontal 50 y z b) =
      (if y = 0 ∧ z < 0 then 1 else 0) + (if y = 20 ∧ z < 0 then -1 else 0) +
      (if y = 10 ∧ z < -5 then -1 else 0) + (if y = -10 ∧ z < 5/3 then 1 else 0) +
      (if y = -20 ∧ z < -35/9 then 1 else 0) := by
  cases b <;> simp only [jumps,Wall.horizontal,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,Link.exponent_mul,Step.jump,exponent_branch] <;>
    norm_num [gen,Fox.count,Fox.countLetter] <;> abel

private theorem horizontal_low (y z : ℝ) (b : Bool) (hz : z < -10) :
    Link.exponent false (jumps Wall.horizontal 50 y z b) = jump y := by
  rw [horizontal]
  simp only [show z < 0 by linarith,show z < -5 by linarith,show z < 5/3 by linarith,
    show z < -35/9 by linarith,and_true,jump,level]
  split_ifs <;> norm_num

private theorem horizontal_high (y z : ℝ) (b : Bool) (hz : 10 < z) :
    Link.exponent false (jumps Wall.horizontal 50 y z b) = 0 := by
  rw [horizontal]
  simp [show ¬ z < 0 by linarith,show ¬ z < -5 by linarith,show ¬ z < 5/3 by linarith,
    show ¬ z < -35/9 by linarith]

private theorem horizontal_far (y z : ℝ) (b : Bool) (hy : 20 < |y|) :
    Link.exponent false (jumps Wall.horizontal 50 y z b) = 0 ∧ jump y = 0 := by
  have h : y ≠ 0 ∧ y ≠ 20 ∧ y ≠ 10 ∧ y ≠ -10 ∧ y ≠ -20 := by
    rcases lt_abs.mp hy with h|h <;> repeat' first | constructor | linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  simp [horizontal,h₁,h₂,h₃,h₄,h₅,jump,level]

private theorem vertical (y z : ℝ) :
    jumps Wall.vertical y 50 z false = 1 := by
  norm_num [jumps,Wall.vertical,Step.jump]

/-- Recover the exponent from the local changes of a path potential. -/
theorem integrate {x y : Complement} (p : Path x y) (w : I → ℤ)
    (h : ∀ t, ∀ᶠ u in 𝓝 t,
      w u - w t = Link.exponent false (grid.atlas.f (p t) (p u)) -
        Link.exponent false (grid.atlas.f (p t) (p t))) :
    Link.exponent false (grid.atlas.travel p) = w 1 - w 0 := by
  let v := grid.atlas.follow p (grid.atlas.start x)
  let f (t : I) := Link.exponent false (v t) - w t
  have hc : IsLocallyConstant f := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro t
    filter_upwards [grid.atlas.follow_chart p (grid.atlas.start x) (p t) t (grid.mem_atlas _),
      h t] with u hu hw
    have e := congrArg (Link.exponent false) hu
    change Link.exponent false (v u * (grid.atlas.f (p t) (p u))⁻¹) =
      Link.exponent false (v t * (grid.atlas.f (p t) (p t))⁻¹) at e
    simp only [Link.exponent_mul,Link.exponent_inv] at e
    unfold f
    omega
  have e : Link.exponent false (v 0) - w 0 = Link.exponent false (grid.atlas.travel p) - w 1 :=
    hc.apply_eq_of_preconnectedSpace 0 1
  rw [show v 0 = 1 by simp [v],Link.exponent_one] at e
  omega

theorem above (y z u v : ℝ) (hz : 0 ≤ z) (h : 20 < |y| ∨ 10 < |z|) :
    Link.exponent false ((raw 50 y z).gauge u v) = 0 := by
  have hd (b : Bool) : Link.exponent false (jumps Wall.horizontal 50 y z b) = 0 := by
    rcases h with h|h
    · exact (horizontal_far y z b h).1
    · exact horizontal_high y z b (by rwa [abs_of_nonneg hz] at h)
  unfold Code.gauge
  split <;> split <;> simp [raw,vertical,hd]

theorem below (y z u v : ℝ) (hz : z ≤ 0) (h : 20 < |y| ∨ 10 < |z|) :
    Link.exponent false ((raw 50 y z).gauge u v) = if v < 0 then 0 else jump y := by
  have hd (b : Bool) : Link.exponent false (jumps Wall.horizontal 50 y z b) = jump y := by
    rcases h with h|h
    · exact (horizontal_far y z b h).1.trans (horizontal_far y z b h).2.symm
    · rw [abs_of_nonpos hz] at h
      exact horizontal_low y z b (by linarith)
  unfold Code.gauge
  split <;> split <;> simp_all only [raw,vertical,Link.exponent_one,one_mul]

theorem longitude_clear (x y u v : ℝ) (hy : 20 < y) :
    Link.exponent false ((raw x y 0).gauge u v) = 0 := by
  have hh (b : Bool) : jumps Wall.horizontal x y 0 b = 1 := by
    have h : y ≠ 0 ∧ y ≠ 20 ∧ y ≠ 10 ∧ y ≠ -10 ∧ y ≠ -20 := by
      repeat' first | constructor | linarith
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
    simp [jumps,Wall.horizontal,Step.jump,h₁,h₂,h₃,h₄,h₅]
  have hv : Link.exponent false (jumps Wall.vertical y x 0 false) = 0 := by
    simp only [jumps,Wall.vertical,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Link.exponent_mul,Step.jump,exponent_branch]
    norm_num [gen,Fox.count,Fox.countLetter,show ¬ y ≤ 20 by linarith,
      show ¬ y ≤ 10 by linarith]
  unfold Code.gauge
  split <;> split <;> simp [raw,hv,hh]

open Real Collar

variable (a : ℝ)

theorem admissible (ha : 3/4 ≤ a ∧ a ≤ 1) : 0 ≤ a ∧ a ≤ 1 := ⟨by linarith [ha.1],ha.2⟩

def incl (ha : 3/4 ≤ a ∧ a ≤ 1) : C(Boundary,Complement) where
  toFun p := ⟨atRadius a (admissible a ha) p,by
    rintro ⟨u,hu⟩
    have h : ‖(core u).2.val‖ ≤ 27/50 := inside (axis u)
    rw [hu,norm_atRadius] at h
    linarith [ha.1]⟩
  continuous_toFun := by fun_prop

variable (ha : 3/4 ≤ a ∧ a ≤ 1)

def loop := (slope 0 1).map (incl a ha).continuous

theorem X_loop (t : I) : X (loop a ha t) = 50 := by
  apply X_solve _ (by norm_num) (by norm_num)
  change (((50+50)/100:ℝ):Angle) = (((0:ℤ) • t.val : ℝ) : Angle)
  exact (angle_eq _ _).mpr ⟨1,by norm_num⟩

theorem coords (t : I) :
    Y (loop a ha t) = 50 * a * cos (2 * π * t.val) ∧
    Wall.Z (loop a ha t) = 50 * a * sin (2 * π * t.val) := by
  have h : (loop a ha t).val.2.val = a • (Circle.exp (2*π*t.val)).val := by
    change a • (Placement.param.symm (((1:ℤ) • t.val : ℝ) : Angle)).val = _
    rw [one_smul,show Placement.param.symm (t.val : Angle) = AddCircle.toCircle (t.val : Angle)
      from AddCircle.homeomorphCircle_apply _ _,AddCircle.toCircle_apply_mk,div_one]
  unfold Y Wall.Z
  rw [h,Circle.coe_exp,Complex.smul_re,Complex.smul_im,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  simp [mul_assoc]

theorem far (t : I) : 20 < |Y (loop a ha t)| ∨ 10 < |Wall.Z (loop a ha t)| := by
  by_contra! h
  have hm := Complex.norm_le_abs_re_add_abs_im (loop a ha t).val.2.val
  have he : ‖(loop a ha t).val.2.val‖ = a := norm_atRadius _ _ _
  rw [he] at hm
  unfold Y Wall.Z at h
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 50)] at h
  linarith [ha.1]

theorem high {t : I} (ht : t.val < 1/2) : 0 ≤ Wall.Z (loop a ha t) := by
  rw [(coords a ha t).2]
  exact mul_nonneg (mul_nonneg (by norm_num) (admissible a ha).1)
    (sin_nonneg_of_mem_Icc ⟨mul_nonneg (by positivity) t.property.1, by nlinarith [pi_pos]⟩)

theorem low {t : I} (ht : 1/2 ≤ t.val) : Wall.Z (loop a ha t) ≤ 0 := by
  rw [(coords a ha t).2]
  have h : 0 ≤ sin (2*π - 2*π*t.val) := sin_nonneg_of_mem_Icc
    ⟨by nlinarith [pi_pos,t.property.2], by nlinarith [pi_pos]⟩
  rw [sin_two_pi_sub] at h
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (admissible a ha).1)
    (by linarith)

def potential (t : I) : ℤ := if t.val < 1/2 then 0 else count (Y (loop a ha t))

theorem count_zero {y : ℝ} (h : y < -20) : count y = 0 := by
  simp [count,stepAt,h,show y < -10 by linarith,show y < 0 by linarith,
    show y < 10 by linarith,show y < 20 by linarith]

theorem count_one {y : ℝ} (h : 20 < y) : count y = 1 := by
  norm_num [count,stepAt,h.not_gt,show ¬y < -10 by linarith,show ¬y < 0 by linarith,
    show ¬y < 10 by linarith,show ¬y < -20 by linarith]

theorem potential_near {t : I} (ht : 1/2 ≤ t.val) :
    ∀ᶠ u in 𝓝 t, potential a ha u = count (Y (loop a ha u)) := by
  rcases ht.eq_or_lt with ht|ht
  · have h : Y (loop a ha t) < -20 := by
      rw [(coords a ha t).1,← ht,show 2*π*(1/2) = π by ring,cos_pi]
      linarith [ha.1]
    filter_upwards [((Y_cont.comp (loop a ha).continuous).tendsto t).eventually
      (gt_mem_nhds h)] with u hu
    change Y (loop a ha u) < -20 at hu
    rw [potential,count_zero hu,ite_self]
  · filter_upwards [(continuous_subtypeVal.tendsto t).eventually (lt_mem_nhds ht)] with u hu
    exact ite_eq_right (show 1/2 < u.val from hu).not_gt

theorem meridian_exp : Link.exponent false (grid.atlas.travel (loop a ha)) = 1 := by
  have hc : 20 < Y (loop a ha 1) := by
    rw [(coords a ha 1).1,Set.Icc.coe_one,mul_one,cos_two_pi]
    linarith [ha.1]
  have h₀ : potential a ha 0 = 0 := by norm_num [potential]
  have h₁ : potential a ha 1 = 1 := by rw [potential,count_one hc]; norm_num
  refine (integrate _ (potential a ha) ?_).trans (by rw [h₁,h₀,sub_zero])
  intro t
  have h (u : I) : grid.atlas.f (loop a ha t) (loop a ha u) =
      (raw 50 (Y (loop a ha t)) (Wall.Z (loop a ha t))).gauge
        (delta (loop a ha t) (loop a ha u)).1 (Y (loop a ha u) - Y (loop a ha t)) := by
    rw [← X_loop a ha t]
    rfl
  rcases lt_or_ge t.val (1/2) with ht|ht
  · filter_upwards [(continuous_subtypeVal.tendsto t).eventually (gt_mem_nhds ht)] with u hu
    rw [h,h,above _ _ _ _ (high a ha ht) (far a ha t),above _ _ _ _ (high a ha ht) (far a ha t),
      potential,potential,ite_eq_left ht,ite_eq_left (show u.val < 1/2 from hu)]
  · filter_upwards [potential_near a ha ht,
      ((Y_cont.comp (loop a ha).continuous).tendsto t).eventually (count_near _)] with u hu hv
    rw [h,h,below _ _ _ _ (low a ha ht) (far a ha t),below _ _ _ _ (low a ha ht) (far a ha t),
      sub_self,ite_eq_right (lt_irrefl _),hu,potential,ite_eq_right (not_lt.mpr ht)]
    simp only [Function.comp_apply] at hv
    rw [hv]
    split <;> simp

def long := (slope 1 0).map (incl a ha).continuous

theorem on_long (t : I) : Y (long a ha t) = 50*a ∧ Wall.Z (long a ha t) = 0 := by
  have h : (long a ha t).val.2.val = a • (1:ℂ) := by
    change a • (Placement.param.symm (((0:ℤ) • t.val : ℝ) : Angle)).val = _
    rw [zero_smul,AddCircle.coe_zero,show Placement.param.symm 0 = AddCircle.toCircle (0:Angle)
      from AddCircle.homeomorphCircle_apply _ _,AddCircle.toCircle_zero,Circle.coe_one]
  unfold Y Wall.Z
  rw [h,Complex.smul_re,Complex.smul_im]
  simp

theorem longitude_exp : Link.exponent false (grid.atlas.travel (long a ha)) = 0 := by
  refine (integrate _ (fun _ => 0) ?_).trans (sub_self _)
  intro t
  have he (u : I) : Link.exponent false (grid.atlas.f (long a ha t) (long a ha u)) = 0 := by
    change Link.exponent false ((raw _ (Y (long a ha t)) (Wall.Z (long a ha t))).gauge _ _) = 0
    rw [(on_long a ha t).1,(on_long a ha t).2]
    exact longitude_clear _ _ _ _ (by linarith [ha.1])
  exact Eventually.of_forall fun u => by rw [he,he]

open Standard (loopClass winding Loops push)

/-- The first wall exponent restricted to the outer boundary. -/
def exponent : Loops mark →* Multiplicative ℤ :=
  (Link.exponentHom false).comp
    ((grid.atlas.hom (incl a ha mark)).comp (push (incl a ha) rfl))

theorem exponent_longitude : (exponent a ha longitude).toAdd = 0 := by
  change Link.exponent false (grid.atlas.hom _ (loopClass (long a ha))) = 0
  rw [Standard.loopClass,grid.atlas.hom_path,longitude_exp]

theorem exponent_meridian : (exponent a ha meridian).toAdd = 1 := by
  change Link.exponent false (grid.atlas.hom _ (loopClass (loop a ha))) = 1
  rw [Standard.loopClass,grid.atlas.hom_path,meridian_exp]

theorem exponent_loop (g : Loops mark) : (exponent a ha g).toAdd = winding across g := by
  conv_lhs => rw [generators g]
  rw [map_mul,map_zpow,map_zpow,toAdd_mul,toAdd_zpow,toAdd_zpow,
    exponent_longitude,exponent_meridian,smul_zero,zero_add,zsmul_one,Int.cast_id]

end
end WildKnot.Clasp.Wall.Outer
