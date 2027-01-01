import Quadrisecants.IndicateAlgebra
import Quadrisecants.IndicateCompact

/-! Local indicability follows from cofinally many subspaces with locally
indicable fundamental groups. The subspaces need not form a sequence and
the maps of fundamental groups need not be injective. -/
namespace Quadrisecants.Indicate
open Set SupportDrop
noncomputable section

variable {X : Type*} [TopologicalSpace X] {U : Set X}

theorem compact_presentation {ι : Type*} [Finite ι] (o : U)
    (p : FreeGroup ι →* FundamentalGroup U o) (R : Set (FreeGroup ι))
    (fr : R.Finite) (sub : R ⊆ p.ker) :
    ∃ (K : Set X) (_ : IsCompact K) (s : K ⊆ U) (h : o.val ∈ K),
      ∃ q : FreeGroup ι →* FundamentalGroup K (atPt h), (inc s h).comp q = p ∧ R ⊆ q.ker := by
  obtain ⟨K,ck,s,h,q,hq⟩ := compact_generators o p
  have eq (r : R) : inc s h (q r) = inc s h 1 := by
    rw [← MonoidHom.comp_apply,hq,map_one]
    exact sub r.2
  choose D cd du hd using fun r : R => compact_eq s h (q r) 1 (eq r)
  let _ : Finite R := fr
  let V := K ∪ ⋃ r, D r
  have kv : K ⊆ V := subset_union_left
  have vu : V ⊆ U := union_subset s (iUnion_subset du)
  refine ⟨V,ck.union (isCompact_iUnion cd),vu,kv h,(inc kv h).comp q,?_,?_⟩
  · rw [← MonoidHom.comp_assoc,inc_comp]
    exact hq
  · intro r hr
    have e := hd ⟨r,hr⟩ kv ((subset_iUnion D ⟨r,hr⟩).trans subset_union_right)
    exact e.trans (map_one _)

theorem of_cofinal (o : U) (h : ∀ K : Set X, IsCompact K → K ⊆ U → o.val ∈ K →
    ∃ V : Set X, K ⊆ V ∧ V ⊆ U ∧ ∀ p : V, LocallyIndicable (FundamentalGroup V p)) :
    LocallyIndicable (FundamentalGroup U o) := by
  apply Lifts.indicable
  intro ι fin p R fr sub
  obtain ⟨K,ck,s,b,q,hq,kr⟩ := compact_presentation o p R fr sub
  obtain ⟨V,kv,vu,ind⟩ := h K ck s b
  refine ⟨FundamentalGroup V (atPt (kv b)),inferInstance,ind _,(inc kv b).comp q,
    inc vu (kv b),?_,?_⟩
  · rw [← MonoidHom.comp_assoc,inc_comp]
    exact hq
  · intro r hr
    change inc kv b (q r) = 1
    rw [MonoidHom.mem_ker.mp (kr hr),map_one]

end
end Quadrisecants.Indicate
