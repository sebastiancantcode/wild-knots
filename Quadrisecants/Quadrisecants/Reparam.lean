import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Parametrizing two approaches to a common endpoint

Both maps reach the endpoint at time one. For the approach from the
right, omitting that time removes the lower end of the image interval.
-/

namespace Quadrisecants.Slit

open Set

noncomputable def aff (a b t : ℝ) : ℝ := (1 - t) * a + t * b

theorem aff_cont (a b : ℝ) : Continuous (aff a b) :=
  ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

@[simp] theorem aff_start (a b : ℝ) : aff a b 0 = a := by simp [aff]

@[simp] theorem aff_stop (a b : ℝ) : aff a b 1 = b := by simp [aff]

variable {a b x : ℝ}

theorem aff_strictMono (h : a < b) : StrictMono (aff a b) := by
  intro s t hst
  unfold aff
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hst)]

theorem aff_strictAnti (h : b < a) : StrictAnti (aff a b) := by
  intro s t hst
  unfold aff
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr hst)]

theorem aff_mapsTo_left (h : a < b) : MapsTo (aff a b) (Icc 0 1) (Icc a b) := by
  simpa only [aff_start,aff_stop] using
    (aff_strictMono h).monotone.mapsTo_Icc (a := 0) (b := 1)

theorem aff_mapsTo_right (h : b < a) : MapsTo (aff a b) (Icc 0 1) (Icc b a) := by
  simpa only [aff_start,aff_stop] using
    (aff_strictAnti h).antitone.mapsTo_Icc (a := 0) (b := 1)

theorem aff_left_tail (h : a < b) (hx : x ∈ Ico (0 : ℝ) 1) :
    aff a b '' Ico x 1 = Ico (aff a b x) b := by
  rw [(aff_cont a b).continuousOn.image_Ico_of_strictMonoOn hx.2.le
    ((aff_strictMono h).strictMonoOn _),aff_stop]

theorem aff_right_tail (h : b < a) (hx : x ∈ Ico (0 : ℝ) 1) :
    aff a b '' Ico x 1 = Ioc b (aff a b x) := by
  rw [(aff_cont a b).continuousOn.image_Ico_of_strictAntiOn hx.2.le
    ((aff_strictAnti h).strictAntiOn _),aff_stop]

theorem aff_left (h : a < b) : aff a b '' Ico 0 1 = Ico a b := by
  simpa only [aff_start] using aff_left_tail h (left_mem_Ico.mpr zero_lt_one)

theorem aff_right (h : b < a) : aff a b '' Ico 0 1 = Ioc b a := by
  simpa only [aff_start] using aff_right_tail h (left_mem_Ico.mpr zero_lt_one)

end Quadrisecants.Slit
