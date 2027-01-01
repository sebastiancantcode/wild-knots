import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Separation.Hausdorff

/-! Descend a disk parametrization through a continuous quotient that
preserves the open disk and identifies only compatible boundary points. -/

namespace Quadrisecants.Reclock

open Set Metric

theorem disk_factor {S : Type*} [TopologicalSpace S] {φ : ℂ → S}
    (hc : ContinuousOn φ (closedBall 0 1)) (hi : InjOn φ (ball 0 1))
    (ho : ∀ W ⊆ ball 0 1, IsOpen W → IsOpen (φ '' W))
    {Q : ℂ → ℂ} (cq : ContinuousOn Q (closedBall 0 1)) (iq : InjOn Q (ball 0 1))
    (qb : Q '' ball 0 1 = ball 0 1) (qs : Q '' sphere 0 1 = sphere 0 1)
    (hf : ∀ x ∈ sphere 0 1, ∀ y ∈ sphere 0 1, Q x = Q y → φ x = φ y) :
    ∃ ψ : ℂ → S, ContinuousOn ψ (closedBall 0 1) ∧ InjOn ψ (ball 0 1) ∧
      (∀ W ⊆ ball 0 1, IsOpen W → IsOpen (ψ '' W)) ∧
      ψ '' ball 0 1 = φ '' ball 0 1 ∧ ψ '' sphere 0 1 = φ '' sphere 0 1 ∧
      ∀ x ∈ closedBall 0 1, ψ (Q x) = φ x := by
  classical
  have qd : Q '' closedBall 0 1 = closedBall 0 1 := by
    rw [← ball_union_sphere,image_union,qb,qs]
  have mb : MapsTo Q (ball 0 1) (ball 0 1) := mapsTo_iff_image_subset.mpr qb.subset
  have ms : MapsTo Q (sphere 0 1) (sphere 0 1) := mapsTo_iff_image_subset.mpr qs.subset
  have fiber {x y} (hx : x ∈ closedBall (0:ℂ) 1) (hy : y ∈ closedBall (0:ℂ) 1)
      (he : Q x = Q y) : φ x = φ y := by
    rw [← ball_union_sphere] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact congrArg φ (iq hx hy he)
    · exact (disjoint_left.mp sphere_disjoint_ball (ms hy) (he ▸ mb hx)).elim
    · exact (disjoint_left.mp sphere_disjoint_ball (ms hx) (he.symm ▸ mb hy)).elim
    · exact hf x hx y hy he
  let ψ := fun z => if hz : z ∈ Q '' closedBall 0 1 then φ hz.choose else φ 0
  have fact (x) (hx : x ∈ closedBall (0:ℂ) 1) : ψ (Q x) = φ x := by
    have hz := mem_image_of_mem Q hx
    rw [show ψ (Q x) = φ hz.choose from dite_eq_left hz]
    exact fiber hz.choose_spec.1 hx hz.choose_spec.2
  have hq : Topology.IsQuotientMap (imageFactorization Q (closedBall (0:ℂ) 1)) :=
    .of_surjective_continuous imageFactorization_surjective (cq.domRestrict.subtype_mk _)
  have cψ : ContinuousOn ψ (Q '' closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict,hq.continuous_iff]
    exact hc.domRestrict.congr fun x => (fact x x.2).symm
  rw [qd] at cψ
  have im (U : Set ℂ) (hu : U ⊆ closedBall 0 1) : ψ '' (Q '' U) = φ '' U := by
    rw [← image_comp]
    exact image_congr (fun x hx => fact x (hu hx))
  refine ⟨ψ,cψ,?_,?_,(congrArg (Set.image ψ) qb.symm).trans (im _ ball_subset_closedBall),
    (congrArg (Set.image ψ) qs.symm).trans (im _ sphere_subset_closedBall),fact⟩
  · intro x hx y hy e
    obtain ⟨s,hs,rfl⟩ := qb.symm.subset hx
    obtain ⟨t,ht,rfl⟩ := qb.symm.subset hy
    rw [fact s (ball_subset_closedBall hs),fact t (ball_subset_closedBall ht)] at e
    exact congrArg Q (hi hs ht e)
  · intro W hw ow
    have eq : Q '' (ball 0 1 ∩ Q ⁻¹' W) = W := by
      rw [image_inter_preimage,qb,inter_eq_right.mpr hw]
    have h := im (ball 0 1 ∩ Q ⁻¹' W) (inter_subset_left.trans ball_subset_closedBall)
    rw [eq] at h
    rw [h]
    exact ho _ inter_subset_left
      ((cq.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball ow)

end Quadrisecants.Reclock
