module

public import WildKnot.TubeLiftPattern

@[expose] public section

/-!
# Extending radial compression to the whole ambient tube

The clasp lies in the transverse disk of radius 27/50. Multiply by the
required constant inside radius 2/3 and interpolate the multiplier linearly
to one on the boundary. The resulting radial distance function is strictly
increasing, so this is a homeomorphism fixed on the outer torus.
-/

namespace WildKnot.Clasp
open Topology Set Standard TubeLift
noncomputable section

namespace Radial
variable (b : Scale)

def factor : ℝ := b.radial.choose

theorem positive : 0 < factor b := b.radial.choose_spec.1

theorem small : factor b < 1 := b.radial.choose_spec.2.1

theorem scale (p : Disk) : (b.g p).val = factor b • p.val :=
  b.radial.choose_spec.2.2 p

def multiplier (s : ℝ) : ℝ :=
  factor b + (1 - factor b) * max 0 (3*s - 2)

theorem mult_pos (s : ℝ) : 0 < multiplier b s :=
  add_pos_of_pos_of_nonneg (positive b) (mul_nonneg (sub_nonneg.mpr (small b).le) (le_max_left _ _))

theorem mono : Monotone (multiplier b) := by
  intro s t h
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (max_le_max_left _ (show 3*s - 2 ≤ 3*t - 2 by linarith)) (sub_nonneg.mpr (small b).le)) _

theorem mult_one : multiplier b 1 = 1 := by
  norm_num [multiplier]

theorem mult_small {s : ℝ} (hs : s ≤ 2/3) : multiplier b s = factor b := by
  rw [multiplier,max_eq_left (by linarith),mul_zero,add_zero]

theorem continuous_mult : Continuous (multiplier b) := by unfold multiplier; fun_prop

def radius (s : ℝ) : ℝ := multiplier b s * s

theorem inc : StrictMonoOn (radius b) (Icc 0 1) := by
  intro s hs t ht h
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left h (mult_pos b s))
    (mul_le_mul_of_nonneg_right (mono b h.le) ht.1)

theorem onto (y : Icc (0 : ℝ) 1) : ∃ s ∈ Icc 0 1, radius b s = y.val := by
  apply intermediate_value_Icc (show (0 : ℝ) ≤ 1 by norm_num)
    (show Continuous (radius b) from (continuous_mult b).mul continuous_id).continuousOn
  simp [radius,mult_one]

def diskMap : C(Disk,Disk) where
  toFun x := ⟨multiplier b ‖x.val‖ • x.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,
      Real.norm_of_nonneg (mult_pos _ _).le]
    have hm : multiplier b ‖x.val‖ ≤ 1 := (mono b (norm_le x)).trans_eq (mult_one b)
    exact (mul_le_of_le_one_right (mult_pos b _).le (norm_le x)).trans hm⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_mult b).comp continuous_subtypeVal.norm).smul continuous_subtypeVal

@[simp] theorem norm_diskMap (x : Disk) : ‖(diskMap b x).val‖ = radius b ‖x.val‖ := by
  change ‖multiplier b ‖x.val‖ • x.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg (mult_pos b _).le]
  rfl

theorem inj : Function.Injective (diskMap b) := by
  intro x y h
  have eh := congrArg (fun z : Disk => ‖z.val‖) h
  change ‖(diskMap b x).val‖ = ‖(diskMap b y).val‖ at eh
  rw [norm_diskMap,norm_diskMap] at eh
  have he := (inc b).injOn ⟨norm_nonneg _,norm_le x⟩ ⟨norm_nonneg _,norm_le y⟩ eh
  have h' : multiplier b ‖x.val‖ • x.val = multiplier b ‖y.val‖ • y.val :=
    congrArg Subtype.val h
  rw [he] at h'
  exact Subtype.ext (smul_right_injective ℂ (mult_pos b _).ne' h')

theorem surj : Function.Surjective (diskMap b) := by
  intro y
  obtain ⟨s,hs,he⟩ := onto b ⟨‖y.val‖,norm_nonneg _,norm_le y⟩
  change multiplier b s * s = ‖y.val‖ at he
  let z := (multiplier b s)⁻¹ • y.val
  have hz : ‖z‖ = s := by
    rw [show z = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr (mult_pos b s)).le,
      ← he,inv_mul_cancel_left₀ (mult_pos b s).ne']
  refine ⟨⟨z,Metric.mem_closedBall.mpr (by rw [dist_zero_right,hz]; exact hs.2)⟩,
    Subtype.ext ?_⟩
  change multiplier b ‖z‖ • z = _
  rw [hz]
  exact smul_inv_smul₀ (mult_pos b s).ne' _

def diskHomeo : Disk ≃ₜ Disk :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (diskMap b) ⟨inj b,surj b⟩)
    (diskMap b).continuous

end Radial

def stretch (b : Scale) : Solid ≃ₜ Solid :=
  (Homeomorph.refl Angle).prodCongr (Radial.diskHomeo b)

@[simp] theorem stretch_base (b : Scale) (x : Solid) : (stretch b x).1 = x.1 := rfl

theorem stretch_fixed (b : Scale) (x : Solid) (hx : ‖x.2.val‖ = 1) : stretch b x = x := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change Radial.multiplier b ‖x.2.val‖ • x.2.val = x.2.val
  rw [hx,Radial.mult_one,one_smul]

theorem stretch_small (b : Scale) (x : Solid) (hx : ‖x.2.val‖ ≤ 2/3) :
    stretch b x = b.map x := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change Radial.multiplier b ‖x.2.val‖ • x.2.val = (b.g x.2).val
  rw [Radial.mult_small b hx,Radial.scale]

theorem stretch_lift (b : Scale) {r : ℕ} (hr : 0 < r) (x : Solid) :
    stretch b (tube.lift r x) = b.map (tube.lift r x) := by
  apply stretch_small
  have he : (tube.lift r x).2 = (tube.original (Lift.cover r x)).2 :=
    by have h := congrArg Prod.snd (tube.projects hr x); exact h
  rw [he]
  exact (inside _).trans (by norm_num)

theorem stretch_axis {r : ℕ} (hr : 0 < r) (θ : Framing) (a b : Scale) (u : Angle) :
    stretch b (tube.lift r (axis u)) = tube.insert r θ a b (axis u) := by
  rw [stretch_lift b hr,tube.insert_core,tube.on_axis]

end
end WildKnot.Clasp
