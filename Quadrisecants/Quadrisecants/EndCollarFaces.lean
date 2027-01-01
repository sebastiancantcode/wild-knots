import Quadrisecants.EndCollarStars
import Mathlib.Analysis.Convex.Contractible

/-!
# Complements of subcomplexes in finite stars

Record a union of relative interiors of faces by its allowed supports.
In a star with a subcomplex removed, the allowed supports form an
order-convex family. Each upper star contracts onto its barycenter.
Two intersecting upper stars meet in the upper star of the union.
-/

namespace Quadrisecants.EndCollar.Link
open Set Topology
noncomputable section

variable {ι : Type*} [Fintype ι] {F : Set (Set ι)} {s : Set ι}

def live (x : ι → ℝ) : Set ι := {i | 0 < x i}

def region (F : Set (Set ι)) : Set (ι → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ live x ∈ F}

def star (F : Set (Set ι)) (s : Set ι) : Set ↥(region F) :=
  {x | s ⊆ live x.val}

theorem open_star : IsOpen (star F s) := by
  have e : star F s = ⋂ i ∈ s, {x : ↥(region F) | 0 < x.val i} := by
    ext x
    simp only [star,live,mem_ofPred_eq,mem_iInter,subset_def]
  rw [e]
  exact (finite_univ.subset (subset_univ s)).isOpen_biInter fun i _ =>
    isOpen_lt continuous_const ((continuous_apply i).comp continuous_subtype_val)

theorem nonempty_live (x : ↥(region F)) : (live x.val).Nonempty := by
  by_contra h
  have eq (i : ι) : x.val i = 0 :=
    le_antisymm (not_lt.mp fun hi => h ⟨i,hi⟩) (x.property.1 i)
  have one := x.property.2.1
  simp [eq] at one

private theorem barycenter (hs : s.Nonempty) (mem : s ∈ F) :
    ∃ x ∈ region F, live x = s := by
  classical
  let t := s.toFinset
  have ht : 0 < (t.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (show t.Nonempty by simpa [t] using hs)
  let x (i : ι) := if i ∈ t then (t.card : ℝ)⁻¹ else 0
  have eq : live x = s := by
    ext i
    change 0 < x i ↔ i ∈ s
    by_cases hi : i ∈ t
    · exact iff_of_true (by simp [x,hi,ht]) (by simpa [t] using hi)
    · simp [x,hi,show i ∉ s by simpa [t] using hi]
  refine ⟨x,⟨fun i => ?_,?_,eq.symm ▸ mem⟩,eq⟩
  · unfold x
    split
    · exact (inv_pos.mpr ht).le
    exact le_rfl
  · unfold x
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ ht.ne']

theorem connected_star (hs : s.Nonempty) (mem : s ∈ F) : IsSimplyConnected (star F s) := by
  obtain ⟨x,xr,sx⟩ := barycenter hs mem
  let R := region F ∩ {y | s ⊆ live y}
  have hx : x ∈ R := ⟨xr,sx.symm.subset⟩
  have st : StarConvex ℝ x R := by
    intro y hy a b ha hb hab
    rcases hb.eq_or_lt with he|hp
    · subst b
      rw [add_zero] at hab
      simpa [hab] using hx
    have eq : live (a • x + b • y) = live y := by
      ext i
      change 0 < a * x i + b * y i ↔ 0 < y i
      refine ⟨fun h => ?_,fun h => add_pos_of_nonneg_of_pos
        (mul_nonneg ha (xr.1 i)) (mul_pos hp h)⟩
      by_contra h'
      have zy := le_antisymm (not_lt.mp h') (hy.1.1 i)
      have zx : x i = 0 := le_antisymm
        (not_lt.mp fun hi => h' (hy.2 (sx.subset hi))) (xr.1 i)
      simp [zx,zy] at h
    refine ⟨⟨fun i => add_nonneg (mul_nonneg ha (xr.1 i)) (mul_nonneg hb (hy.1.1 i)),?_,
      eq.symm ▸ hy.1.2.2⟩,Subset.trans hy.2 eq.symm.subset⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,xr.2.1,hy.1.2.1,mul_one,hab]
  let _ := st.contractibleSpace ⟨x,hx⟩
  have eq : Subtype.val '' star F s = R := by
    ext y
    exact ⟨fun ⟨z,hz,e⟩ => e ▸ (show z.val ∈ R from ⟨z.property,hz⟩),
      fun h => ⟨⟨y,h.1⟩,h.2,rfl⟩⟩
  rw [← IsEmbedding.subtypeVal.isSimplyConnected_image,eq]
  exact inferInstanceAs (SimplyConnectedSpace ↥R)

def Filled (F : Set (Set ι)) : Prop :=
  ∀ ⦃s t u⦄, s ∈ F → u ∈ F → s ⊆ t → t ⊆ u → t ∈ F

theorem finite (fill : Filled F) :
    Finite (ZerothHomotopy ↥(region F)) ∧
      ∀ o, Group.FG (FundamentalGroup ↥(region F) o) := by
  let I := {s : Set ι // s.Nonempty ∧ s ∈ F}
  let U (i : I) := star F i.val
  apply finite_of_stars (U := U) (fun _ => open_star)
    (fun x => ⟨⟨live x.val,nonempty_live x,x.property.2.2⟩,Subset.rfl⟩)
    (fun i => connected_star i.property.1 i.property.2)
  rintro i j ⟨x,hx,hx'⟩
  have eq : U i ∩ U j = star F (i.val ∪ j.val) := by
    ext z
    exact union_subset_iff.symm
  rw [eq]
  exact (connected_star (i.property.1.mono subset_union_left)
    (fill i.property.2 x.property.2.2 subset_union_left (union_subset hx hx'))).isPathConnected

omit [Fintype ι] in
/-- A prescribed face is present, the support belongs to the complex,
and the support does not belong to the removed subcomplex. -/
theorem filled_sdiff {A B : Set (Set ι)} (a : IsLowerSet A) (b : IsLowerSet B)
    (base : Set ι) : Filled {s | base ⊆ s ∧ s ∈ A ∧ s ∉ B} := by
  intro s t u hs hu st tu
  exact ⟨hs.1.trans st,a tu hu.2.1,fun h => hs.2.2 (b st h)⟩

end
end Quadrisecants.EndCollar.Link
