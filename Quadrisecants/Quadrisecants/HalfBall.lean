import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Local sides of a straightened crosscut

Choose the ball in the target chart small enough that its entire inverse
image lies in the original disk. Each open half of the ball is convex,
so two points that cannot be joined must be on opposite sides.
-/

namespace Quadrisecants.Slit

open Set Metric

theorem half_ball {ρ : ℝ} (hp : 0 < ρ) {S : Set ℂ} (H : ℂ ≃ₜ ℂ) (h0 : H 0 = 0)
    (he : ∀ z : ℂ, ‖z‖ ≤ ρ → (z ∈ S ↔ (H z).im ≠ 0 ∨ 1 < ‖H z‖)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ S, ∀ y ∈ S, ‖H x‖ < ε → ‖H y‖ < ε →
      ¬ JoinedIn S x y → (H x).im * (H y).im < 0 := by
  have hz : H.symm 0 = 0 := (congrArg H.symm h0).symm.trans (H.symm_apply_apply _)
  have hc : ContinuousAt H.symm (0 : ℂ) := H.symm.continuous.continuousAt
  obtain ⟨r,hr,hsmall⟩ := Metric.continuousAt_iff.mp hc ρ hp
  let ε := min r 1
  have local_mem {z : ℂ} (hb : z ∈ ball 0 ε) : H.symm z ∈ S ↔ z.im ≠ 0 := by
    have hd : dist z 0 < r := lt_of_lt_of_le hb (min_le_left r 1)
    have hρ := hsmall hd
    rw [hz,dist_zero_right] at hρ
    have h1 := (mem_ball_zero_iff.mp hb).le.trans (min_le_right r 1)
    rw [he _ hρ.le,H.apply_symm_apply,or_iff_left (not_lt.mpr h1)]
  refine ⟨ε,lt_min hr zero_lt_one,?_⟩
  intro x hx y hy hxb hyb hsep
  have bx : H x ∈ ball 0 ε := mem_ball_zero_iff.mpr hxb
  have by' : H y ∈ ball 0 ε := mem_ball_zero_iff.mpr hyb
  have nx : (H x).im ≠ 0 := (local_mem bx).mp (by simpa using hx)
  have ny : (H y).im ≠ 0 := (local_mem by').mp (by simpa using hy)
  have same {U : Set ℂ} (hU : Convex ℝ U) (hn : ∀ z ∈ U, z.im ≠ 0)
      (hxU : H x ∈ U) (hyU : H y ∈ U) : False := by
    have hj : JoinedIn (ball 0 ε ∩ U) (H x) (H y) :=
      .of_segment_subset (((convex_ball 0 ε).inter hU).segment_subset ⟨bx,hxU⟩ ⟨by',hyU⟩)
    have hm : MapsTo H.symm (ball 0 ε ∩ U) S :=
      fun z h => (local_mem h.1).mpr (hn z h.2)
    have hmapped := (hj.map H.symm.continuous.continuousOn).mono hm.image_subset
    rw [H.symm_apply_apply,H.symm_apply_apply] at hmapped
    exact hsep hmapped
  have hlow : Convex ℝ {z : ℂ | z.im < 0} :=
    convex_halfSpace_lt (.mk Complex.add_im Complex.smul_im) _
  have hhigh : Convex ℝ {z : ℂ | 0 < z.im} :=
    convex_halfSpace_gt (.mk Complex.add_im Complex.smul_im) _
  rcases nx.lt_or_gt with hx' | hx' <;> rcases ny.lt_or_gt with hy' | hy'
  · exact (same hlow (fun _ h => ne_of_lt h) hx' hy').elim
  · exact mul_neg_of_neg_of_pos hx' hy'
  · exact mul_neg_of_pos_of_neg hx' hy'
  exact (same hhigh (fun _ h => ne_of_gt h) hx' hy').elim

end Quadrisecants.Slit
