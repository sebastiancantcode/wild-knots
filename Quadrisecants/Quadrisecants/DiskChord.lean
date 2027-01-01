import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# A boundary path and a chord in a parametrized disk

The disk map need only be injective on the open ball. Strict convexity puts
the open chord there, while both endpoint images lie on the given path.
-/

namespace Quadrisecants.Jordan

open Set Metric

theorem two_paths {X : Type*} [TopologicalSpace X] {P U : Set X}
    {β : ℝ → X} {a b : ℝ} {φ : ℂ → X}
    (hd : Disjoint U P) (hab : a < b) (hc : ContinuousOn β (Icc a b))
    (hi : InjOn β (Icc a b)) (hP : β '' Icc a b ⊆ P)
    (hφ : ContinuousOn φ (closedBall 0 1)) (hι : InjOn φ (ball 0 1))
    (hU : φ '' ball 0 1 = U) (ha : β a ∈ φ '' closedBall 0 1)
    (hb : β b ∈ φ '' closedBall 0 1) :
    ∃ p q : Path (β a) (β b), Function.Injective p ∧ Function.Injective q ∧
      range p = β '' Icc a b ∧ range p ∩ range q = {β a, β b} ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → q t ∈ U := by
  have hr : range (Path.segment a b) = Icc a b := by
    rw [Path.range_segment, segment_eq_Icc hab.le]
  let p := (Path.segment a b).map' (f := β) (by rwa [hr])
  have ip : Function.Injective p := by
    have hm (t) : Path.segment a b t ∈ Icc a b := hr.subset (mem_range_self t)
    exact fun s t e ↦ Path.segment_injective_of_ne hab.ne (hi (hm s) (hm t) e)
  have rp : range p = β '' Icc a b := by
    change range (β ∘ Path.segment a b) = _
    rw [range_comp, hr]
  have hp : range p ⊆ P := rp.subset.trans hP
  obtain ⟨x, hx, ex⟩ := ha
  obtain ⟨y, hy, ey⟩ := hb
  have ne : x ≠ y := by
    intro e
    exact hab.ne (hi (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
      (ex.symm.trans ((congrArg φ e).trans ey)))
  have hs : range (Path.segment x y) ⊆ closedBall 0 1 := by
    rw [Path.range_segment]
    exact (convex_closedBall _ _).segment_subset hx hy
  let q : Path (β a) (β b) := ((Path.segment x y).map' (hφ.mono hs)).cast ex.symm ey.symm
  have inside (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) : Path.segment x y t ∈ ball 0 1 :=
    openSegment_subset_ball_of_ne hx hy ne (lineMap_mem_openSegment ℝ x y
      (show (t : ℝ) ∈ Ioo 0 1 from
        ⟨unitInterval.pos_iff_ne_zero.mpr h₀, unitInterval.lt_one_iff_ne_one.mpr h₁⟩))
  have mid (t : unitInterval) (h₀ : t ≠ 0) (h₁ : t ≠ 1) : q t ∈ U :=
    hU.subset ⟨_, inside t h₀ h₁, rfl⟩
  have edge (t : unitInterval) (ht : q t ∈ P) : t = 0 ∨ t = 1 :=
    or_iff_not_imp_left.mpr fun h₀ ↦ by_contra fun h₁ ↦
      disjoint_left.mp hd (mid t h₀ h₁) ht
  have same (t : unitInterval) (ht : q t ∈ P) : p t = q t := by
    rcases edge t ht with rfl | rfl <;> simp
  have inner (t : unitInterval) (ht : q t ∉ P) : Path.segment x y t ∈ ball 0 1 := by
    apply inside t
    · rintro rfl
      exact ht (q.source.symm ▸ hp p.source_mem_range)
    · rintro rfl
      exact ht (q.target.symm ▸ hp p.target_mem_range)
  refine ⟨p, q, ip, ?_, rp, ?_, mid⟩
  · intro s t e
    by_cases h : q s ∈ P
    · exact ip ((same s h).trans (e.trans (same t (e ▸ h)).symm))
    · exact Path.segment_injective_of_ne ne (hι (inner s h) (inner t (e ▸ h)) e)
  · refine Subset.antisymm ?_ (pair_subset ⟨p.source_mem_range, q.source_mem_range⟩
      ⟨p.target_mem_range, q.target_mem_range⟩)
    rintro _ ⟨hz, t, rfl⟩
    rcases edge t (hp hz) with rfl | rfl <;> simp

end Quadrisecants.Jordan
