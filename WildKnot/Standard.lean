module

public import WildKnot.Placement

@[expose] public section

/-!
# A solid torus around the round circle

The transverse coordinates on the unit disk give signed radial displacement
and height, both rescaled by one half. In particular the entire tube avoids
the vertical line. Concentric shrinkings are embeddings fixing the core.
-/

open Topology Set

namespace WildKnot.Standard
noncomputable section

abbrev Disk := ↥(Metric.closedBall (0 : ℂ) 1)

def center : Disk := ⟨0, by simp⟩

theorem norm_le (x : Disk) : ‖x.val‖ ≤ 1 := by
  simpa only [dist_zero_right] using Metric.mem_closedBall.mp x.property

def radius (x : Disk) : ℝ := 1 + x.val.re / 2

theorem radius_pos (x : Disk) : 0 < radius x := by
  have h := abs_le.mp ((Complex.abs_re_le_norm x.val).trans (norm_le x))
  unfold radius
  linarith

def chart : C(Angle × Disk, ℂ × ℝ) where
  toFun p := ((radius p.2 : ℂ) * (Placement.param.symm p.1).val, p.2.val.im / 2)
  continuous_toFun := by unfold radius; fun_prop

theorem norm_chart (p : Angle × Disk) : ‖(chart p).1‖ = radius p.2 := by
  change ‖(radius p.2 : ℂ) * (Placement.param.symm p.1).val‖ = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (radius_pos _).le,
    Circle.norm_coe, mul_one]

theorem chart_emb : IsEmbedding chart := by
  apply IsClosedEmbedding.isEmbedding
  apply chart.continuous.isClosedEmbedding
  rintro ⟨u,x⟩ ⟨v,y⟩ e
  have hr : radius x = radius y := by
    rw [← show ‖(chart (u,x)).1‖ = radius x from norm_chart _, e, norm_chart]
  have hf : (radius x : ℂ) * (Placement.param.symm u).val =
      (radius y : ℂ) * (Placement.param.symm v).val := congrArg Prod.fst e
  rw [hr] at hf
  have hs : x.val.im / 2 = y.val.im / 2 := congrArg Prod.snd e
  apply Prod.ext
  · exact Placement.param.symm.injective (Subtype.ext
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (radius_pos y).ne') hf))
  · apply Subtype.ext
    apply Complex.ext
    · unfold radius at hr
      change x.val.re = y.val.re
      linarith
    · change x.val.im = y.val.im
      linarith

@[simp] theorem core (z : Circle) : chart (Placement.param z, center) = roundCircle z := by
  change ((radius center : ℂ) * (Placement.param.symm (Placement.param z)).val,
    center.val.im / 2) = (z.val, 0)
  simp [radius,center]

theorem shrink (ε : ℝ) (he : 0 < ε) :
    ∃ g : C(Disk,Disk), IsEmbedding g ∧ g center = center ∧
      (∀ x : Disk, dist (g x) center < ε) ∧
      ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ x : Disk, (g x).val = a • x.val := by
  let a := min (ε / 2) (1/2)
  have ha : 0 < a := lt_min (half_pos he) (by norm_num)
  have ha' : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hae : a < ε := (min_le_left _ _).trans_lt (half_lt_self he)
  have hb (x : Disk) : ‖a • x.val‖ ≤ a := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le (norm_le x)
  have hs (x : Disk) : a • x.val ∈ Metric.closedBall (0:ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hb x).trans ha'.le
  let g : C(Disk,Disk) :=
    ⟨fun x => ⟨a • x.val, hs x⟩, (continuous_subtypeVal.const_smul a).subtype_mk hs⟩
  refine ⟨g,?_,?_,?_,a,ha,ha',fun _ => rfl⟩
  · apply IsClosedEmbedding.isEmbedding
    apply g.continuous.isClosedEmbedding
    intro x y h
    exact Subtype.ext (smul_right_injective ℂ ha.ne' (congrArg Subtype.val h))
  · apply Subtype.ext
    exact smul_zero a
  · intro x
    rw [Subtype.dist_eq]
    change dist (a • x.val) 0 < ε
    rw [dist_zero_right]
    exact (hb x).trans_lt hae

end
end WildKnot.Standard
