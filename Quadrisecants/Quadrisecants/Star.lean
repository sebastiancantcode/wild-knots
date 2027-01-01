import Quadrisecants.Repeated

/-!
# Counting lines based at a nonflat point

Every neighborhood has infinitely many marked quadrisecants through the
point, or infinitely many distinct lines with exactly three local hits,
the two other hits lying strictly on the same side. The alternatives can
coexist. A line here is its full carrier, so changing sign cannot double
the count.
-/

namespace Quadrisecants.Star

open Set Filter
open scoped Topology
open Quadrisecants.Local Quadrisecants.Wild Quadrisecants.Repeated Quadrisecants.Columns

section Count

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def fourThrough (K : Set E) (p : E) := {Q ∈ marked K | p ∈ Q}

def carrier (p v : E) : Set E := range fun t : ℝ => t • v + p

def exactLines (K : Set E) (p : E) : Set (Set E) :=
  {L | ∃ v : E, ‖v‖ = 1 ∧ L = carrier p v ∧
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ K ∩ L = {p,a • v + p,b • v + p}}

variable {K : Set E} {p : E}

theorem carrier_collinear (p v : E) : Collinear ℝ (carrier p v) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨p,v,?_⟩
  rintro _ ⟨t,rfl⟩
  exact ⟨t,rfl⟩

theorem cover (hp : p ∈ K) : Repeated.hits K p ⊆
    (⋃₀ fourThrough K p) ∪ (⋃ L ∈ exactLines K p, K ∩ L) := by
  rintro x ⟨hx,hxp,y,hy,hyp,hyx,he⟩
  by_cases hbad : x ∈ ⋃₀ fourThrough K p
  · exact Or.inl hbad
  right
  let v := direction (x - p)
  have h₁ := direction_spec (norm_pos_iff.mpr (sub_ne_zero.mpr hxp))
  have h₂ := direction_spec (norm_pos_iff.mpr (sub_ne_zero.mpr hyp))
  have ex : ‖x-p‖ • v + p = x := by rw [show ‖x-p‖ • v = x-p from h₁.2, sub_add_cancel]
  have ey : ‖y-p‖ • v + p = y := by
    unfold v
    rw [← he, h₂.2, sub_add_cancel]
  have hm : p ∈ carrier p v := ⟨0, by simp⟩
  have hmx : x ∈ carrier p v := ⟨_,ex⟩
  have hmy : y ∈ carrier p v := ⟨_,ey⟩
  refine mem_iUnion.mpr ⟨carrier p v, mem_iUnion.mpr ⟨?_,⟨hx,hmx⟩⟩⟩
  refine ⟨v,h₁.1,rfl,‖x - p‖,‖y - p‖,norm_pos_iff.mpr (sub_ne_zero.mpr hxp),
    norm_pos_iff.mpr (sub_ne_zero.mpr hyp),?_,?_⟩
  · intro h
    rw [h,ey] at ex
    exact hyx ex
  rw [ex,ey]
  apply Subset.antisymm
  · intro z hz
    by_contra he'
    simp only [mem_insert_iff,mem_singleton_iff,not_or] at he'
    apply hbad
    refine mem_sUnion.mpr ⟨{z,x,y,p},⟨⟨?_,?_,?_⟩,by simp⟩,by simp⟩
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hz.1,hx,hy,hp⟩
    · exact ncard_eq_four.mpr ⟨z,x,y,p,he'.2.1,he'.2.2,he'.1,hyx.symm,hxp,hyp,rfl⟩
    · apply (carrier_collinear p v).subset
      simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨hz.2,hmx,hmy,hm⟩
  · simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨⟨hp,hm⟩,⟨hx,hmx⟩,⟨hy,hmy⟩⟩

theorem count (hp : p ∈ K) (hi : (Repeated.hits K p).Infinite) :
    (fourThrough K p).Infinite ∨ (exactLines K p).Infinite := by
  by_cases h : (fourThrough K p).Finite
  · right
    intro hL
    apply hi
    have hf : (⋃₀ fourThrough K p).Finite :=
      h.sUnion (fun _ hQ => finite_of_ncard_ne_zero (by rw [hQ.1.2.1]; decide))
    have ht : (⋃ L ∈ exactLines K p, K ∩ L).Finite := by
      apply hL.biUnion
      rintro L ⟨v,_,_,a,b,_,_,_,he⟩
      rw [he]
      exact ((finite_singleton _).insert _).insert _
    exact (hf.union ht).subset (cover hp)
  · exact Or.inl h

end Count

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S] {k : S → E} {p : E}

theorem dichotomy (hk : Topology.IsEmbedding k) (hp : p ∈ wildSet (range k))
    {U : Set E} (hU : U ∈ 𝓝 p) :
    (fourThrough (range k ∩ U) p).Infinite ∨ (exactLines (range k ∩ U) p).Infinite :=
  count ⟨hp.1,mem_of_mem_nhds hU⟩ (infinite_hits hk hp hU)

theorem exact_of_finite (hk : Topology.IsEmbedding k) (hp : p ∈ wildSet (range k))
    {U : Set E} (hU : U ∈ 𝓝 p) (hf : (marked (range k ∩ U)).Finite) :
    (exactLines (range k ∩ U) p).Infinite :=
  (dichotomy hk hp hU).resolve_left (fun h => h (hf.subset fun _ hQ => hQ.1))

end Quadrisecants.Star

