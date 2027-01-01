import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UnitInterval

/-! A continuous clock that stops exactly on constant subintervals.

For a starting time `a`, record the largest truncated displacement from
`f a` up to time `t`. A positively weighted sum over a dense set of starting
times detects motion even when the path returns to an earlier position. -/

namespace Quadrisecants.Reclock

open Set
open scoped unitInterval

variable {X : Type*} [MetricSpace X] (f : I → X)

private noncomputable def sample (a t x : I) : ℝ :=
  min 1 (dist (f a) (f (max a (min t x))))

private noncomputable def motion (a t : I) : ℝ :=
  sSup (sample f a t '' univ)

private theorem sample_bdd (a t : I) : BddAbove (sample f a t '' univ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact min_le_left _ _

private theorem motion_bounds (a t : I) : motion f a t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · have h : 0 ≤ sample f a t a := le_min zero_le_one dist_nonneg
    exact h.trans (le_csSup (sample_bdd f a t) (mem_image_of_mem _ (mem_univ _)))
  · apply csSup_le (univ_nonempty.image _)
    rintro _ ⟨x, _, rfl⟩
    exact min_le_left _ _

private theorem motion_start {a t : I} (h : t ≤ a) : motion f a t = 0 := by
  have he : sample f a t = fun _ => 0 := by
    funext x
    simp [sample, max_eq_left ((min_le_left t x).trans h)]
  simp [motion, he]

private theorem motion_mono (a : I) : Monotone (motion f a) := by
  intro s t hst
  apply csSup_le_csSup (sample_bdd f a t) (univ_nonempty.image _)
  rintro _ ⟨x, _, rfl⟩
  refine ⟨min s x, mem_univ _, ?_⟩
  simp only [sample, min_eq_right ((min_le_left s x).trans hst)]

private theorem motion_cont (hf : Continuous f) {Y : Type*} [TopologicalSpace Y]
    {a t : Y → I} (ha : Continuous a) (ht : Continuous t) :
    Continuous (fun y => motion f (a y) (t y)) := by
  apply isCompact_univ.continuous_sSup (f := fun y => sample f (a y) (t y))
  change Continuous (fun y : Y × I =>
    min 1 (dist (f (a y.1)) (f (max (a y.1) (min (t y.1) y.2)))))
  fun_prop

private theorem motion_flat {s t : I} (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, f u = f s) (a : I) : motion f a s = motion f a t := by
  suffices sample f a s = sample f a t by rw [motion, motion, this]
  funext x
  unfold sample
  rcases le_total x s with hx | hx
  · rw [min_eq_right hx, min_eq_right (hx.trans hst)]
  rcases le_total t a with ha | ha
  · rw [max_eq_left ((min_le_left s x).trans (hst.trans ha)),
      max_eq_left ((min_le_left t x).trans ha)]
  rw [min_eq_left hx, h (max a s) ⟨le_max_right _ _, max_le ha hst⟩,
    h (max a (min t x)) ⟨(le_min hst hx).trans (le_max_right _ _),
      max_le ha (min_le_left _ _)⟩]

private theorem motion_detects {s t : I} (h : motion f s s = motion f s t) :
    ∀ u ∈ Icc s t, f u = f s := by
  intro u hu
  have hm : sample f s t u ≤ motion f s t :=
    le_csSup (sample_bdd f s t) (mem_image_of_mem _ (mem_univ u))
  rw [← h, motion_start f le_rfl, sample, min_eq_right hu.2, max_eq_right hu.1] at hm
  have hd := (min_le_iff.mp hm).resolve_left (not_le.mpr zero_lt_one)
  exact (dist_eq_zero.mp (hd.antisymm dist_nonneg)).symm

private noncomputable def term (n : ℕ) (t : I) : ℝ :=
  (1 / 2 : ℝ) ^ n * motion f (TopologicalSpace.denseSeq I n) t

private noncomputable def elapsed (t : I) : ℝ := ∑' n, term f n t

private theorem term_bounds (n : ℕ) (t : I) : term f n t ∈ Icc (0 : ℝ) ((1 / 2 : ℝ) ^ n) := by
  obtain ⟨hl, hr⟩ := motion_bounds f (TopologicalSpace.denseSeq I n) t
  have hp : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
  exact ⟨mul_nonneg hp hl, mul_le_of_le_one_right hp hr⟩

private theorem term_sum (t : I) : Summable (fun n => term f n t) :=
  Summable.of_nonneg_of_le (fun n => (term_bounds f n t).1)
    (fun n => (term_bounds f n t).2) summable_geometric_two

private theorem term_mono (n : ℕ) : Monotone (term f n) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (motion_mono f _ h) (by positivity)

private theorem elapsed_cont (hf : Continuous f) : Continuous (elapsed f) := by
  refine continuous_tsum (f := term f) (fun n => ?_) summable_geometric_two ?_
  · exact continuous_const.mul (motion_cont f hf continuous_const continuous_id)
  intro n t
  rw [Real.norm_eq_abs, abs_of_nonneg (term_bounds f n t).1]
  exact (term_bounds f n t).2

private theorem elapsed_mono : Monotone (elapsed f) :=
  fun s t h => Summable.tsum_le_tsum (fun n => term_mono f n h) (term_sum f s) (term_sum f t)

private theorem elapsed_zero : elapsed f 0 = 0 := by
  have h (a : I) : motion f a 0 = 0 := motion_start f a.property.1
  simp [elapsed, term, h]

private theorem elapsed_eq (hf : Continuous f) {s t : I} (hst : s ≤ t) :
    elapsed f s = elapsed f t ↔ ∀ u ∈ Icc s t, f u = f s := by
  constructor
  · intro h
    have hd (n : ℕ) : motion f (TopologicalSpace.denseSeq I n) s =
        motion f (TopologicalSpace.denseSeq I n) t := by
      by_contra hne
      have hlt : term f n s < term f n t :=
        mul_lt_mul_of_pos_left ((motion_mono f _ hst).lt_of_ne hne) (by positivity)
      exact (Summable.tsum_lt_tsum (fun i => term_mono f i hst) hlt
        (term_sum f s) (term_sum f t)).ne h
    have he : (fun a => motion f a s) = (fun a => motion f a t) :=
      (TopologicalSpace.denseRange_denseSeq I).equalizer
        (motion_cont f hf continuous_id continuous_const)
        (motion_cont f hf continuous_id continuous_const) (funext hd)
    exact motion_detects f (congrFun he s)
  · intro h
    unfold elapsed
    exact tsum_congr fun n => congrArg ((1 / 2 : ℝ) ^ n * ·) (motion_flat f hst h _)

theorem clock (hf : Continuous f) (hne : ∃ a b, f a ≠ f b) :
    ∃ c : I → I, Continuous c ∧ Monotone c ∧ c 0 = 0 ∧ c 1 = 1 ∧
      ∀ s t, s ≤ t → (c s = c t ↔ ∀ u ∈ Icc s t, f u = f s) := by
  have hp : 0 < elapsed f 1 := by
    rw [← elapsed_zero f]
    apply (elapsed_mono f zero_le_one).lt_of_ne
    intro h
    obtain ⟨a, b, hab⟩ := hne
    have hflat := (elapsed_eq f hf zero_le_one).mp h
    exact hab ((hflat a a.property).trans (hflat b b.property).symm)
  let c (t : I) : I := ⟨elapsed f t / elapsed f 1, by
    have hl : elapsed f 0 ≤ elapsed f t := elapsed_mono f t.property.1
    rw [elapsed_zero] at hl
    exact ⟨div_nonneg hl hp.le, (div_le_one hp).mpr (elapsed_mono f t.property.2)⟩⟩
  refine ⟨c, ((elapsed_cont f hf).div_const _).subtype_mk _,
    fun _ _ h => div_le_div_of_nonneg_right (elapsed_mono f h) hp.le, ?_, ?_, ?_⟩
  · exact Subtype.ext (show elapsed f 0 / elapsed f 1 = 0 by rw [elapsed_zero, zero_div])
  · exact Subtype.ext (div_self hp.ne')
  · intro s t hst
    rw [← Subtype.val_injective.eq_iff]
    exact (div_left_inj₀ hp.ne').trans (elapsed_eq f hf hst)

end Quadrisecants.Reclock
