module

public import WildKnot.FramingCyclic
public import WildKnot.FramingWallCalibration
public import WildKnot.TubeLiftPatternWalls

@[expose] public section

/-!
# A meridian in the actual clasp tube

On the second edge, at parameter 7/8, a unit normal circle has coordinates
X = 55 − cos, Y = cos and Z = sin. Its only wall is the downward strip of
arc 2, crossed positively. The atlas transport around that circle is the
positive generator itself.
-/

namespace WildKnot.Clasp.Wall.Fiber

open Topology Filter Fox unitInterval TubeLift TubeLift.Framing Standard Miter Real
noncomputable section

def station : I := ⟨7/8, by constructor <;> norm_num⟩

def angle : Angle := (time 1 station : Angle)

def point : Boundary := parameter (angle,0)

def circle : Path point point where
  toFun t := parameter (angle,(t.val : Angle))
  continuous_toFun := by fun_prop
  source' := by simp [point]
  target' := by
    have h : ((1:ℝ) : Angle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨1,one_smul _ _⟩
    change parameter (angle, ((1:ℝ) : Angle)) = _
    rw [h]
    rfl

def start : Complement := inclusion tube.original tube.emb point

def loop : Path start start := circle.map (inclusion tube.original tube.emb).continuous

def normal (t : I) := toDisk (t.val : Angle)

theorem eval_normal (t : I) : (loop t).val =
    (((((edge 1).atDisk station (normal t)).x / 100 : ℝ) : Angle),
        transverse 1 station (normal t)) :=
  eval_patch 1 station (normal t)

theorem strip_point (p : Disk) :
    (edge 1).atDisk station p = ⟨5 - p.val.re,p.val.re,p.val.im⟩ := by
  norm_num [edge,station,Edge.atDisk,Vertex.atDisk,interp,blend,vertex]
  constructor <;> [ring;constructor <;> ring]

theorem coords (t : I) :
    X (loop t) = 55 - (normal t).val.re ∧
    Y (loop t) = (normal t).val.re ∧
    Wall.Z (loop t) = (normal t).val.im := by
  have hb := abs_le.mp (re_le (normal t))
  refine ⟨X_solve _ (by linarith) (by linarith) ?_,?_⟩
  · rw [eval_normal,strip_point]
    change (((55 - (normal t).val.re + 50)/100 : ℝ) : Angle) =
      (((5 - (normal t).val.re)/100 : ℝ) : Angle)
    exact (angle_eq _ _).mpr ⟨1,by push_cast; ring⟩
  · unfold Y Wall.Z
    rw [eval_normal]
    simp only [transverse,strip_point,yz_re,yz_im]
    constructor <;> ring

theorem trig (t : I) :
    Y (loop t) = cos (2 * π * t.val) ∧ Wall.Z (loop t) = sin (2 * π * t.val) := by
  have he : (normal t).val = (Circle.exp (2 * π * t.val)).val := by
    change (Placement.param.symm (t.val : Angle)).val = _
    rw [show Placement.param.symm (t.val : Angle) = AddCircle.toCircle (t.val : Angle) from
      AddCircle.homeomorphCircle_apply _ _,AddCircle.toCircle_apply_mk,div_one]
  rw [(coords t).2.1,(coords t).2.2,he,Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  exact ⟨rfl,rfl⟩

theorem raw_fiber (x y z : ℝ) (hx : 54 ≤ x ∧ x ≤ 56) (hy : |y| ≤ 1) :
    raw x y z = if y = 0 ∧ z < 0 then ⟨gen 2,gen 2,1,1⟩ else ⟨1,1,1,1⟩ := by
  obtain ⟨hl,hu⟩ := abs_le.mp hy
  have hh (b : Bool) : jumps horizontal x y z b =
      if y = 0 ∧ z < 0 then gen 2 else 1 := by
    have hne : y ≠ 20 ∧ y ≠ 10 ∧ y ≠ -10 ∧ y ≠ -20 := by repeat' first | constructor | linarith
    have hm : 40 < x := by linarith [hx.1]
    have hn : x < 60 := by linarith [hx.2]
    cases b <;> simp [jumps,horizontal,Step.jump,hne.1,hne.2.1,hne.2.2.1,hne.2.2.2,
      hm,hm.le,hm.not_gt,hm.not_ge,hn,hn.le]
  have hv (b : Bool) : jumps vertical y x z b = 1 := by
    have h : x ≠ 0 ∧ x ≠ 20 ∧ x ≠ 60 ∧ x ≠ 70 ∧ x ≠ 40 ∧ x ≠ 30 := by
      repeat' first | constructor | linarith [hx.1,hx.2]
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := h
    simp [jumps,vertical,Step.jump,h₀,h₁,h₂,h₃,h₄,h₅]
  rw [raw,hh,hh,hv,hv]
  split <;> rfl

theorem code (t : I) : raw (X (loop t)) (Y (loop t)) (Wall.Z (loop t)) =
    if Y (loop t) = 0 ∧ Wall.Z (loop t) < 0 then ⟨gen 2,gen 2,1,1⟩ else ⟨1,1,1,1⟩ := by
  rw [(coords t).1,(coords t).2.1]
  have hb := abs_le.mp (re_le (normal t))
  exact raw_fiber _ _ _ (by constructor <;> linarith) (re_le _)

def hit (t : I) : Prop := Y (loop t) = 0 ∧ Wall.Z (loop t) < 0

theorem second_half {t : I} (h : hit t) : 1/2 < t.val := by
  by_contra! ht
  have ha : 0 ≤ sin (2 * π * t.val) := sin_nonneg_of_mem_Icc
    ⟨mul_nonneg (by positivity) t.property.1,by nlinarith [pi_pos]⟩
  exact h.2.not_ge ((trig t).2.symm ▸ ha)

theorem off_real {t : I} (h : ¬ hit t) (ht : 1/2 ≤ t.val) : Y (loop t) ≠ 0 := by
  intro hy
  rcases ht.eq_or_lt with he|he
  · rw [(trig t).1,← he,show 2*π*(1/2) = π by ring,cos_pi] at hy
    norm_num at hy
  rcases t.property.2.eq_or_lt with hu|hu
  · rw [(trig t).1,hu,mul_one,cos_two_pi] at hy
    norm_num at hy
  have ha : 0 < sin (2*π - 2*π*t.val) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [sin_two_pi_sub] at ha
  exact h ⟨hy,by rw [(trig t).2]; linarith⟩

def value (t : I) : Link :=
  if t.val < 1/2 then 1 else if Y (loop t) < 0 then 1 else gen 2

theorem constant_off {t : I} (h : ¬ hit t) : ∀ᶠ u in 𝓝 t, value u = value t := by
  have hc := (Y_cont.comp loop.continuous).tendsto t
  rcases lt_or_ge t.val (1/2) with ht|ht
  · filter_upwards [(continuous_subtypeVal.tendsto t).eventually (gt_mem_nhds ht)] with u hu
    simp [-one_div,value,ht,show u.val < 1/2 from hu]
  rcases (off_real h ht).lt_or_gt with hy|hy
  · filter_upwards [hc.eventually (gt_mem_nhds hy)] with u hu
    simp [value,hy,show Y (loop u) < 0 from hu]
  have ht' : 1/2 < t.val := by
    refine lt_of_le_of_ne ht ?_
    intro he
    rw [(trig t).1,← he,show 2*π*(1/2) = π by ring,cos_pi] at hy
    norm_num at hy
  filter_upwards [hc.eventually (lt_mem_nhds hy),
    (continuous_subtypeVal.tendsto t).eventually (lt_mem_nhds ht')] with u hu hv
  simp [-one_div,value,hy.not_gt,(show 0 < Y (loop u) from hu).not_gt,ht'.not_gt,
    (show 1/2 < u.val from hv).not_gt]

theorem label_off {t : I} (h : ¬ hit t) (u : I) : grid.atlas.f (loop t) (loop u) = 1 := by
  change (raw (X (loop t)) (Y (loop t)) (Wall.Z (loop t))).gauge _ _ = 1
  unfold hit at h
  rw [code,ite_eq_right h]

  simp [Code.gauge]

theorem label_hit {t : I} (h : hit t) {u : I} (hu : 1/2 < u.val) :
    grid.atlas.f (loop t) (loop u) = value u := by
  change (raw (X (loop t)) (Y (loop t)) (Wall.Z (loop t))).gauge
    (delta (loop t) (loop u)).1 (delta (loop t) (loop u)).2 = _
  unfold hit at h
  rw [code,ite_eq_left h,delta_snd,h.1,sub_zero]

  simp [-one_div,Code.gauge,value,hu.not_gt]

theorem travel : grid.atlas.travel loop = gen 2 := by
  have h : grid.atlas.travel loop = (value 0)⁻¹ * value 1 := by
    apply grid.atlas.travel_eq
    intro t
    refine ⟨loop t,grid.mem_atlas _,?_⟩
    by_cases ht : hit t
    · have hv := second_half ht
      filter_upwards [(continuous_subtypeVal.tendsto t).eventually (lt_mem_nhds hv)] with u hu
      rw [label_hit ht hu,label_hit ht hv,mul_inv_cancel,mul_inv_cancel]
    filter_upwards [constant_off ht] with u hu
    rw [hu,label_off ht,label_off ht]
  rw [h]
  have hs : Y start = 1 := by simpa using (trig 1).1
  norm_num [value,hs]

end
end WildKnot.Clasp.Wall.Fiber
