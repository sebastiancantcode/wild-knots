import Quadrisecants.FoldTails

/-!
# The two approaches to the base of a fold

An intact fold is traversed once in each direction. On an open tail there
is room on both sides of the fold for two additional pieces. Their angular
images miss the fold except at the common base, and are disjoint from one
another away from it. The extra pieces need not themselves be simple.
-/

namespace Quadrisecants.Approach

open Set Quadrisecants.FoldTails Quadrisecants.Families Quadrisecants.Fold
open Quadrisecants.Matching

variable {E : Type*} [NormedAddCommGroup E]

structure Incoming (h : ℝ → E) (α l u r β : ℝ) : Prop where
  left : α < l
  lu : l < u
  ur : u < r
  right : r < β
  cont : ContinuousOn h (Icc α β)
  unit : ∀ t ∈ Icc α β, ‖h t‖ = 1
  simple : InjOn h (Icc l u)
  simple' : InjOn h (Icc u r)
  image : h '' Icc l u = h '' Icc u r
  base : h l = h r
  avoid_left : ∀ s ∈ Ico α l, h s ∉ h '' Icc l u
  avoid_right : ∀ s ∈ Ioc r β, h s ∉ h '' Icc l u
  separate : Disjoint (h '' Ico α l) (h '' Ioc r β)

variable [InnerProductSpace ℝ E] {γ η : ℝ → E} {B a b l u r : ℝ} {C : Set (ℝ × ℝ)}

private theorem extend_interval {T : Set ℝ} (ho : IsOpen T) (hlr : l ≤ r) (hs : Icc l r ⊆ T) :
    ∃ α β, α < l ∧ r < β ∧ Icc α β ⊆ T := by
  obtain ⟨α, hα, hL⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hs (left_mem_Icc.mpr hlr))))
  obtain ⟨β, hβ, hR⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hs (right_mem_Icc.mpr hlr))))
  refine ⟨α, β, hα, hβ, ?_⟩
  rw [← Icc_union_Icc_eq_Icc hα.le (hlr.trans hβ.le), ← Icc_union_Icc_eq_Icc hlr hβ.le]
  exact union_subset hL (union_subset hs hR)

/-- The no-straddling condition rules out a repeated angular value
whenever its parameters span an end of the fold from outside. -/
theorem incoming (htwo : TwoVisits γ B)
    (he : pairs (look η) (tails a b) ⊆ ⋃₀ whole γ B a b)
    (hc : C ∈ whole γ B a b) (hf : IsFold C l u r) (keep : C ⊆ pairs (look η) (tails a b))
    (hcont : ContinuousOn (look η) (tails a b)) (hu : ∀ t ∈ tails a b, ‖look η t‖ = 1) :
    ∃ α β, Incoming (look η) α l u r β := by
  have hlr := hf.left_lt.trans hf.right_lt
  have hs := interval_subset_tails hc hf
  have ho : IsOpen (tails a b) := isOpen_Ioo.union isOpen_Ioo
  obtain ⟨α, β, hα, hβ, ht⟩ := extend_interval ho hlr.le hs
  have hL : Ico α l ⊆ tails a b := (Ico_subset_Icc_self.trans
    (Icc_subset_Icc le_rfl (hlr.trans hβ).le)).trans ht
  have hR : Ioc r β ⊆ tails a b := (Ioc_subset_Icc_self.trans
    (Icc_subset_Icc (hα.trans hlr).le le_rfl)).trans ht
  have hM : Icc l u ⊆ tails a b := (Icc_subset_Icc le_rfl hf.right_lt.le).trans hs
  have confined {x y : ℝ} (hx : x ∈ tails a b) (hy : y ∈ tails a b)
      (hxy : x < y) (hval : look η x = look η y) (hxr : x ≤ r) (hly : l ≤ y) :
      l ≤ x ∧ y ≤ r := by
    have hp : (x, y) ∈ pairs (look η) (tails a b) := ⟨⟨hx, hy⟩, hxy, hval⟩
    rcases current_separation htwo he hc hf hp with hm | hl | hr
    · exact ⟨(coordinates hf hm).1.1, (coordinates hf hm).2.2⟩
    · exact (hl.not_ge hly).elim
    · exact (hr.not_ge hxr).elim
  obtain ⟨hi, hj, him⟩ := current_simple_arc htwo he hc hf keep
  refine ⟨α, β, hα, hf.left_lt, hf.right_lt, hβ, hcont.mono ht,
    fun t hx => hu t (ht hx), hi, hj, him, (keep hf.base).2.2, ?_, ?_, ?_⟩
  · rintro s hs' ⟨t, htm, heq⟩
    exact hs'.2.not_ge (confined (hL hs') (hM htm) (hs'.2.trans_le htm.1)
      heq.symm (hs'.2.trans hlr).le htm.1).1
  · rintro s hs' ⟨t, htm, heq⟩
    have htr := htm.2.trans_lt hf.right_lt
    exact hs'.1.not_ge (confined (hM htm) (hR hs') (htr.trans hs'.1)
      heq htr.le (hlr.trans hs'.1).le).2
  · rw [disjoint_left]
    rintro _ ⟨s, hs', rfl⟩ ⟨t, ht', heq⟩
    have hsr := hs'.2.trans hlr
    exact hs'.2.not_ge (confined (hL hs') (hR ht') (hsr.trans ht'.1)
      heq.symm hsr.le (hlr.trans ht'.1).le).1

end Quadrisecants.Approach
