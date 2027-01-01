import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-! Extend a continuous injective real parameter on a compact interval
to a homeomorphism of the line. -/

namespace Quadrisecants.Slit

open Set

private theorem extend_increasing {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    ∃ h : ℝ ≃ₜ ℝ, ∀ t ∈ Icc a b, h t = f t := by
  let p := projIcc a b hab
  let g := fun x : ℝ => x - (p x : ℝ) + f (p x)
  have agree (t : ℝ) (ht : t ∈ Icc a b) : g t = f t := by
    simp [g,p,projIcc_of_mem hab ht]
  have mono : StrictMono g := by
    intro x y hxy
    have hle : (p x : ℝ) ≤ p y := monotone_projIcc hab hxy.le
    rcases hle.eq_or_lt with heq | hlt
    · unfold g
      rw [heq]
      exact add_lt_add_left (sub_lt_sub_right hxy _) _
    have hd : |(p y : ℝ) - p x| ≤ |y - x| := abs_projIcc_sub_projIcc hab
    rw [abs_of_nonneg (sub_nonneg.mpr hlt.le), abs_of_nonneg (sub_nonneg.mpr hxy.le)] at hd
    exact add_lt_add_of_le_of_lt (by linarith) (hm (p x).property (p y).property hlt)
  have onto : Function.Surjective g := by
    intro y
    rcases le_total y (f a) with hy | hy
    · refine ⟨y - f a + a, ?_⟩
      have ht : y - f a + a ≤ a := by linarith
      simp only [g,p,projIcc_of_le_left hab ht]
      linarith
    rcases le_total y (f b) with hy' | hy'
    · obtain ⟨x,hx,hf⟩ := intermediate_value_Icc hab hc ⟨hy,hy'⟩
      exact ⟨x,(agree x hx).trans hf⟩
    · refine ⟨y - f b + b, ?_⟩
      have ht : b ≤ y - f b + b := by linarith
      simp only [g,p,projIcc_of_right_le hab ht]
      linarith
  exact ⟨(mono.orderIsoOfSurjective g onto).toHomeomorph,agree⟩

theorem extend_index {f : ℝ → ℝ} (hc : ContinuousOn f (Set.Icc (-1) 1))
    (hi : Set.InjOn f (Set.Icc (-1) 1)) :
    ∃ h : ℝ ≃ₜ ℝ, ∀ t ∈ Set.Icc (-1:ℝ) 1, h t = f t := by
  have hab : (-1:ℝ) ≤ 1 := neg_le_self zero_le_one
  rcases hc.strictMonoOn_of_injOn_Icc' hab hi with hm | hm
  · exact extend_increasing hab hc hm
  have hn : StrictMonoOn (fun x => -f x) (Icc (-1) 1) :=
    fun _ hx _ hy hxy => neg_lt_neg (hm hx hy hxy)
  obtain ⟨g,hg⟩ := extend_increasing hab hc.neg hn
  refine ⟨g.trans (Homeomorph.neg ℝ),?_⟩
  intro t ht
  change -g t = f t
  rw [hg t ht]
  exact neg_neg (f t)

end Quadrisecants.Slit
