import Quadrisecants.Columns
import Mathlib.Tactic.FieldSimp

/-!
# Viewing a secant column from a moving point

Matching the affine parameters before and after translating the origin
determines a candidate height. At a coincidence the reverse triangle
inequality bounds its absolute value by the distance moved.
-/

noncomputable section
namespace Quadrisecants.Columns

open Set

variable {E : Type*} [NormedAddCommGroup E]
variable {p q y : E} {η z : ℝ}

/-- Height in the original column corresponding to height zero in the
column based at `y`. -/
def movingHeight (p q y : E) : ℝ :=
  ‖q‖ - ‖q - y‖ * ((‖p‖ - ‖q‖) / (‖p - y‖ - ‖q - y‖))

theorem movingHeight_zero (h : ‖q‖ < ‖p‖) : movingHeight p q 0 = 0 := by
  simp [movingHeight, div_self (sub_pos.mpr h).ne']

theorem movingHeight_lt (h : ‖q‖ < ‖p‖) (hq : 0 < ‖q - y‖)
    (hy : ‖q - y‖ < ‖p - y‖) : movingHeight p q y < ‖q‖ :=
  sub_lt_self _ (mul_pos hq (div_pos (sub_pos.mpr h) (sub_pos.mpr hy)))

theorem u_movingHeight (h : ‖q‖ < ‖p‖) (hy : ‖q - y‖ < ‖p - y‖) :
    Secant.u ‖p‖ ‖q‖ (movingHeight p q y) = Secant.u ‖p - y‖ ‖q - y‖ 0 := by
  have h₁ := (sub_pos.mpr h).ne'
  have h₂ := (sub_pos.mpr hy).ne'
  unfold Secant.u movingHeight
  field_simp
  ring

section

variable [NormedSpace ℝ E]

theorem point_injective (h : ‖q‖ < ‖p‖) : Function.Injective (point p q) :=
  Secant.column_injective h (fun e => h.ne (congrArg norm e.symm))

theorem point_movingHeight_sub (h : ‖q‖ < ‖p‖) (hy : ‖q - y‖ < ‖p - y‖) :
    point p q (movingHeight p q y) - y = point (p - y) (q - y) 0 := by
  unfold point Secant.column
  rw [u_movingHeight h hy]
  module

theorem point_movingHeight_iff (h : ‖q‖ < ‖p‖) (hq : 0 < ‖q - y‖)
    (hy : ‖q - y‖ < ‖p - y‖) :
    point p q (movingHeight p q y) = y ↔ direction (p - y) = direction (q - y) := by
  rw [← sub_eq_zero, point_movingHeight_sub h hy, point_zero_iff hq hy neg_one_lt_zero hq]
  exact and_iff_right rfl

private theorem column_bound (y : E) (h : ‖q‖ < ‖p‖) (hz : z < ‖q‖) :
    |Secant.u ‖p‖ ‖q‖ z * ‖q - y‖ - (Secant.u ‖p‖ ‖q‖ z - 1) * ‖p - y‖| ≤
      ‖point p q z - y‖ := by
  let u := Secant.u ‖p‖ ‖q‖ z
  have hu : 1 < u := Secant.u_gt_one h hz
  have e : point p q z - y = u • (q - y) - (u - 1) • (p - y) := by
    unfold point Secant.column u
    module
  rw [e]
  have hb := abs_norm_sub_norm_le (u • (q - y)) ((u - 1) • (p - y))
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans hu), abs_of_pos (sub_pos.mpr hu)] at hb
  exact hb

/-- Below the nearer endpoint, the height never exceeds the distance
from the origin in absolute value. -/
theorem height_le_norm (h : ‖q‖ < ‖p‖) (hz : z < ‖q‖) : |z| ≤ ‖point p q z‖ := by
  simpa only [sub_zero, Secant.coefficient_difference h] using column_bound 0 h hz

theorem movingHeight_le_norm (h : ‖q‖ < ‖p‖) (hq : 0 < ‖q - y‖)
    (hy : ‖q - y‖ < ‖p - y‖) (hd : direction (p - y) = direction (q - y)) :
    |movingHeight p q y| ≤ ‖y‖ := by
  have hb := height_le_norm h (movingHeight_lt h hq hy)
  rw [(point_movingHeight_iff h hq hy).mpr hd] at hb
  exact hb

theorem eq_movingHeight (h : ‖q‖ < ‖p‖) (hy : ‖q - y‖ < ‖p - y‖)
    (hz : z < ‖q‖) (he : point p q z = y) : z = movingHeight p q y := by
  have hb := column_bound y h hz
  rw [he, sub_self, norm_zero] at hb
  have e := abs_eq_zero.mp (hb.antisymm (abs_nonneg _))
  apply Secant.u_injective h
  rw [u_movingHeight h hy]
  apply mul_right_cancel₀ (sub_pos.mpr hy).ne'
  rw [Secant.u_mul hy]
  linarith only [e]

theorem point_eq_iff_movingHeight (h : ‖q‖ < ‖p‖) (hq : 0 < ‖q - y‖)
    (hy : ‖q - y‖ < ‖p - y‖) (hz : z < ‖q‖) :
    point p q z = y ↔ z = movingHeight p q y ∧ direction (p - y) = direction (q - y) := by
  rw [← point_movingHeight_iff h hq hy]
  constructor
  · intro he
    have e := eq_movingHeight h hy hz he
    exact ⟨e, e ▸ he⟩
  · rintro ⟨rfl, he⟩
    exact he

theorem direction_iff_existsUnique_point (hη : η < ‖q‖) (h : ‖q‖ < ‖p‖)
    (hs : ‖y‖ < η) (hy : ‖q - y‖ < ‖p - y‖) :
    direction (p - y) = direction (q - y) ↔
      ∃! z : ℝ, z ∈ Icc (-η) η ∧ point p q z = y := by
  have hq : 0 < ‖q - y‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (fun e => (hs.trans hη).ne (congrArg norm e.symm)))
  constructor
  · intro hd
    have hb := (movingHeight_le_norm h hq hy hd).trans hs.le
    exact ⟨movingHeight p q y, ⟨abs_le.mp hb, (point_movingHeight_iff h hq hy).mpr hd⟩,
      fun _ hz => eq_movingHeight h hy (hz.1.2.trans_lt hη) hz.2⟩
  · rintro ⟨z, ⟨hz, he⟩, _⟩
    exact ((point_eq_iff_movingHeight h hq hy (hz.2.trans_lt hη)).mp he).2

theorem direction_iff_exists_point (hη : η < ‖q‖) (h : ‖q‖ < ‖p‖)
    (hs : ‖y‖ < η) (hy : ‖q - y‖ < ‖p - y‖) :
    direction (p - y) = direction (q - y) ↔
      ∃ z ∈ Icc (-η) η, point p q z = y := by
  constructor
  · exact fun hd => ((direction_iff_existsUnique_point hη h hs hy).mp hd).exists
  · rintro ⟨z, hz, he⟩
    exact (direction_iff_existsUnique_point hη h hs hy).mpr
      ⟨z, ⟨hz, he⟩, fun _ hw => point_injective h (hw.2.trans he.symm)⟩

end

variable {T : Type*} [TopologicalSpace T] {P Q Y : T → E}

theorem movingHeight_continuousAt {t : T} (hp : ContinuousAt P t) (hq : ContinuousAt Q t)
    (hy : ContinuousAt Y t) (h : ‖Q t - Y t‖ < ‖P t - Y t‖) :
    ContinuousAt (fun i => movingHeight (P i) (Q i) (Y i)) t :=
  hq.norm.sub ((hq.sub hy).norm.mul ((hp.norm.sub hq.norm).div
    ((hp.sub hy).norm.sub (hq.sub hy).norm) (sub_pos.mpr h).ne'))

theorem movingHeight_continuous (hp : Continuous P) (hq : Continuous Q) (hy : Continuous Y)
    (h : ∀ t, ‖Q t - Y t‖ < ‖P t - Y t‖) :
    Continuous (fun i => movingHeight (P i) (Q i) (Y i)) :=
  continuous_iff_continuousAt.mpr fun t =>
    movingHeight_continuousAt hp.continuousAt hq.continuousAt hy.continuousAt (h t)

/-- A single neighborhood of the origin works on a compact parameter
base, even at parameters where the directions differ. -/
theorem movingHeight_uniform [CompactSpace T] (hp : Continuous P) (hq : Continuous Q)
    (h : ∀ t, ‖Q t‖ < ‖P t‖) (hη : 0 < η) :
    ∃ δ ∈ Ioo (0 : ℝ) η, ∀ y : E, ‖y‖ < δ → ∀ t,
      ‖Q t - y‖ < ‖P t - y‖ ∧ |movingHeight (P t) (Q t) y| < η := by
  let U := {v : T × E | ‖Q v.1 - v.2‖ < ‖P v.1 - v.2‖ ∧
    |movingHeight (P v.1) (Q v.1) v.2| < η}
  have sub : (univ : Set T) ×ˢ ({0} : Set E) ⊆ interior U := by
    rintro ⟨t, y⟩ ⟨_, hy⟩
    change y = 0 at hy
    subst y
    have hv : ‖Q t - 0‖ < ‖P t - 0‖ := by simpa using h t
    have hc : ContinuousAt (fun v : T × E => movingHeight (P v.1) (Q v.1) v.2) (t, 0) :=
      movingHeight_continuousAt (hp.comp continuous_fst).continuousAt
        (hq.comp continuous_fst).continuousAt continuous_snd.continuousAt hv
    have hl : |movingHeight (P t) (Q t) 0| < η := by simpa [movingHeight_zero (h t)]
    have ho := isOpen_lt ((hq.comp continuous_fst).sub (continuous_snd (Y := E))).norm
      ((hp.comp continuous_fst).sub continuous_snd).norm
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem (ho.mem_nhds (x := (t, 0)) hv) (hc.abs (isOpen_Iio.mem_nhds hl)))
  obtain ⟨_, W, _, hw, ht, hz, hm⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton isOpen_interior sub
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hz (mem_singleton 0)))
  obtain ⟨δ, hd, hδ⟩ := exists_between (lt_min hε hη)
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hδ
  refine ⟨δ, ⟨hd, h₂⟩, fun y hy t => ?_⟩
  have hyw : y ∈ W := he (by simpa [Metric.mem_ball] using hy.trans h₁)
  exact interior_subset (hm (a := (t, y)) ⟨ht (mem_univ t), hyw⟩)

end Quadrisecants.Columns
