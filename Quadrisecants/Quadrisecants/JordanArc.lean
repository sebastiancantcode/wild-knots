import Quadrisecants.DiskChord
import Quadrisecants.JordanSide
import Quadrisecants.FaceInputs

/-!
# Recovering boundary arcs from a disk map

An arc of the obstacle and the image of a chord form two injective
paths with just their ends in common. The rest of the obstacle is
connected, so a side avoiding it approaches the whole arc.
-/

namespace Quadrisecants.Jordan

open Set Metric

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {P U : Set S}

omit [T2Space S] [CompactSpace S] in
/-- A connected component acquires new closure points only in the obstacle. -/
theorem domain_bounds (hp : Face.PathDomain P U) : Disjoint U P ∧ closure U ⊆ U ∪ P := by
  obtain ⟨z,hz,h⟩ := hp.2.2
  rw [h]
  let D := connectedComponentIn Pᶜ z
  have pre : IsPreconnected (closure D ∩ Pᶜ) :=
    isPreconnected_connectedComponentIn.subset_closure
      (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left
  have sub : closure D ∩ Pᶜ ⊆ D := pre.subset_connectedComponentIn
    ⟨subset_closure (mem_connectedComponentIn hz),hz⟩ inter_subset_right
  refine ⟨disjoint_left.mpr fun _ e => connectedComponentIn_subset _ _ e,?_⟩
  intro x hx
  by_cases h' : x ∈ P
  · exact .inr h'
  exact .inl (sub ⟨hx,h'⟩)

theorem arc_boundary (charts : ∀ o : S, Nonempty (({o}ᶜ : Set S) ≃ₜ ℂ))
    (ext : Face.Extension S) : Face.ArcBoundary S := by
  intro P U hp β a b hab hc hi hL hn ha hb
  obtain ⟨φ,cf,jf,op,hu,_,cov,_⟩ := ext P U hp
  have hU : IsOpen U := hu ▸ op _ Subset.rfl isOpen_ball
  obtain ⟨dis,bound⟩ := domain_bounds hp
  obtain ⟨p,q,ip,iq,ep,meet,hq⟩ :=
    two_paths dis hab hc hi hL cf jf hu (cov ha) (cov hb)
  have eq : P \ (range p ∪ range q) = P \ β '' Icc a b := by
    rw [ep]
    refine Subset.antisymm (fun _ h => ⟨h.1,fun e => h.2 (.inl e)⟩) ?_
    rintro y ⟨hy,hny⟩
    refine ⟨hy,?_⟩
    rintro (h|⟨t,rfl⟩)
    · exact hny h
    have h₀ : t ≠ 0 := by
      rintro rfl
      exact hny ⟨a,left_mem_Icc.mpr hab.le,q.source.symm⟩
    have h₁ : t ≠ 1 := by
      rintro rfl
      exact hny ⟨b,right_mem_Icc.mpr hab.le,q.target.symm⟩
    exact disjoint_left.mp dis (hq t h₀ h₁) hy
  obtain ⟨t,h₀,h₁⟩ := mid_time
  exact ep.symm.subset.trans (subset_union_left.trans
    (trace charts p q ip iq meet (eq.symm ▸ hn) hU bound
      ⟨q t,.inr ⟨t,rfl⟩,hq t h₀ h₁⟩))

end Quadrisecants.Jordan
