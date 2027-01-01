import Quadrisecants.Windows
import Mathlib.Order.CompleteLatticeIntervals

/-!
# The sides of a disk in a chart

The two connected half-squares avoid the boundary. The chart need only
contain a neighborhood at one point of the axis to witness both sides.
-/

namespace Quadrisecants.Separator

open Set Realize
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {D L : Set X}

theorem disk_sides (hclosed : IsClosed D) (hL : L ⊆ D) (hopen : IsOpen (D \ L))
    (hdense : D ⊆ closure (D \ L)) (φ : Coord → Coord → X)
    (hc : Continuous (Function.uncurry φ)) (axis : ∀ x y, φ x y ∈ L ↔ y = Sided.zero)
    (x₀ : Coord) (hneigh : range (Function.uncurry φ) ∈ 𝓝 (φ x₀ Sided.zero))
    (exterior : φ x₀ Sided.zero ∈ closure Dᶜ) :
    (∀ x y, φ x y ∈ D ↔ (y : ℝ) ≤ 0) ∨ (∀ x y, φ x y ∈ D ↔ 0 ≤ (y : ℝ)) := by
  have : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩
  have : PreconnectedSpace Coord := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have side (I : Set Coord) (hi : IsPreconnected I) (hz : Sided.zero ∉ I) :
      (∀ x y, y ∈ I → φ x y ∈ D) ∨ (∀ x y, y ∈ I → φ x y ∉ D) := by
    have hp := (isPreconnected_univ.prod hi).image _ hc.continuousOn
    have hs : Function.uncurry φ '' (univ ×ˢ I) ⊆ (D \ L) ∪ Dᶜ := by
      rintro _ ⟨⟨x,y⟩, ⟨_,hy⟩, rfl⟩
      by_cases h : φ x y ∈ D
      · exact .inl ⟨h, fun hl ↦ hz ((axis x y).mp hl ▸ hy)⟩
      · exact .inr h
    have hd : Disjoint (D \ L) Dᶜ := disjoint_compl_right.mono_left sdiff_subset
    exact (hp.subset_or_subset hopen hclosed.isOpen_compl hd hs).imp
      (fun h x y hy ↦ (h ⟨(x,y), ⟨mem_univ _,hy⟩, rfl⟩).1)
      (fun h x y hy ↦ h ⟨(x,y), ⟨mem_univ _,hy⟩, rfl⟩)
  have on_axis (x : Coord) : φ x Sided.zero ∈ D := hL ((axis _ _).mpr rfl)
  obtain ⟨_, ⟨⟨a,b⟩, rfl⟩, hin, hoff⟩ :=
    mem_closure_iff_nhds.mp (hdense (on_axis x₀)) _ hneigh
  obtain ⟨_, ⟨⟨c,d⟩, rfl⟩, hout⟩ := mem_closure_iff_nhds.mp exterior _ hneigh
  have hb : b ≠ Sided.zero := fun h ↦ hoff ((axis a b).mpr h)
  have hd : d ≠ Sided.zero := fun h ↦ hout (h ▸ on_axis c)
  rcases side (Iio Sided.zero) isPreconnected_Iio (by simp) with lo | lo <;>
    rcases side (Ioi Sided.zero) isPreconnected_Ioi (by simp) with up | up
  · exact (hout (hd.lt_or_gt.elim (lo c d) (up c d))).elim
  · left
    intro x y
    change φ x y ∈ D ↔ y ≤ Sided.zero
    exact ⟨fun h ↦ le_of_not_gt fun hy ↦ up x y hy h,
      fun h ↦ h.eq_or_lt.elim (fun e ↦ e.symm ▸ on_axis x) (lo x y)⟩
  · right
    intro x y
    change φ x y ∈ D ↔ Sided.zero ≤ y
    exact ⟨fun h ↦ le_of_not_gt fun hy ↦ lo x y hy h,
      fun h ↦ h.eq_or_lt.elim (fun e ↦ e ▸ on_axis x) (up x y)⟩
  · exact (hb.lt_or_gt.elim (lo a b) (up a b) hin).elim

end Quadrisecants.Separator
