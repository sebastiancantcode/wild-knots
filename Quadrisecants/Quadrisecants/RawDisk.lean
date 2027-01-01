import Quadrisecants.FaceInputs

/-! A continuous disk parametrization determines its boundary image.
No condition on the fibers of boundary points is needed here. -/

namespace Quadrisecants.Face

open Set Metric

def DiskTheorem (S : Type*) [TopologicalSpace S] : Prop :=
  ∀ P U : Set S, PathDomain P U →
    ∃ φ : ℂ → S, ContinuousOn φ (closedBall 0 1) ∧ InjOn φ (ball 0 1) ∧
      (∀ W ⊆ ball 0 1, IsOpen W → IsOpen (φ '' W)) ∧ φ '' ball 0 1 = U

variable {S : Type*} [TopologicalSpace S] {P U : Set S}

private theorem boundary_outside {φ : ℂ → S} (hc : ContinuousOn φ (closedBall 0 1))
    (hi : InjOn φ (ball 0 1)) (ho : ∀ W ⊆ ball 0 1, IsOpen W → IsOpen (φ '' W))
    {x : ℂ} (hx : x ∈ sphere 0 1) : φ x ∉ φ '' ball 0 1 := by
  rintro ⟨y,hy,he⟩
  obtain ⟨r,hr,hr'⟩ := exists_between (mem_ball.mp hy)
  have sub : ball (0:ℂ) r ⊆ ball 0 1 := ball_subset_ball hr'.le
  let A := ball (0:ℂ) 1 ∩ (closedBall 0 r)ᶜ
  have hx' : x ∈ closure A := by
    apply isClosed_closedBall.isOpen_compl.closure_inter
    rw [closure_ball (0:ℂ) one_ne_zero]
    exact ⟨sphere_subset_closedBall hx,fun h => hr'.not_ge
      ((mem_sphere.mp hx).ge.trans (mem_closedBall.mp h))⟩
  have c : ContinuousOn φ (closure A) :=
    hc.mono (closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall)
  have out : φ '' A ⊆ (φ '' ball 0 r)ᶜ := by
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
    exact hs.2 ((hi (sub ht) hs.1 e) ▸ ball_subset_closedBall ht)
  have hn := closure_minimal out (ho _ sub isOpen_ball).isClosed_compl
  exact hn (c.image_closure (mem_image_of_mem φ hx')) ⟨y,mem_ball.mpr hr,he⟩

theorem disk_boundary [T2Space S] (charts : ∀ o : S, Nonempty (({o}ᶜ : Set S) ≃ₜ ℂ))
    (hp : PathDomain P U) {φ : ℂ → S} (hc : ContinuousOn φ (closedBall 0 1))
    (hi : InjOn φ (ball 0 1)) (ho : ∀ W ⊆ ball 0 1, IsOpen W → IsOpen (φ '' W))
    (hu : φ '' ball 0 1 = U) :
    MapsTo φ (sphere 0 1) P ∧ φ '' closedBall 0 1 = closure U ∧
      (φ '' sphere 0 1).Nontrivial := by
  have hcl : φ '' closedBall 0 1 = closure U := by
    rw [← hu]
    refine Subset.antisymm ?_ (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall _ _).image_of_continuousOn hc).isClosed)
    rw [← closure_ball (0:ℂ) one_ne_zero] at hc ⊢
    exact hc.image_closure
  obtain ⟨_,hnt,z,hz,eq⟩ := hp
  have sub : U ⊆ Pᶜ := eq ▸ connectedComponentIn_subset _ _
  have zu : z ∈ U := eq ▸ mem_connectedComponentIn hz
  have hu' : closure U ∩ Pᶜ ⊆ U := by
    have h : U ⊆ closure U ∩ Pᶜ := subset_inter subset_closure sub
    have pc : IsPreconnected U := eq ▸ isPreconnected_connectedComponentIn
    exact ((pc.subset_closure h inter_subset_left).subset_connectedComponentIn
      (h zu) inter_subset_right).trans eq.symm.subset
  have hb : MapsTo φ (sphere 0 1) P := by
    intro x hx
    by_contra hn
    have h := hcl.subset (mem_image_of_mem φ (sphere_subset_closedBall hx))
    exact boundary_outside hc hi ho hx (hu.symm.subset (hu' ⟨h,hn⟩))
  refine ⟨hb,hcl,?_⟩
  have one : (1:ℂ) ∈ sphere 0 1 := mem_sphere_zero_iff_norm.mpr norm_one
  have hm := mem_image_of_mem φ one
  by_contra hn
  have sing := Set.not_nontrivial_iff.mp hn
  obtain ⟨e⟩ := charts (φ 1)
  have pc : IsPreconnected ({φ 1}ᶜ : Set S) := by
    have h := isPreconnected_range (continuous_subtype_val.comp e.symm.continuous)
    rwa [range_comp,e.symm.surjective.range_eq,image_univ,Subtype.range_val] at h
  have cover : ({φ 1}ᶜ : Set S) ⊆ U ∪ (closure U)ᶜ := by
    intro y hy
    by_cases hc' : y ∈ closure U
    · have h := hcl.symm.subset hc'
      rw [← ball_union_sphere,image_union,hu] at h
      exact Or.inl (h.resolve_right fun h' => hy (sing h' hm))
    exact Or.inr hc'
  have op : IsOpen U := hu ▸ ho _ Subset.rfl isOpen_ball
  have all := pc.subset_left_of_subset_union op isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) cover
    ⟨z,fun h => hz ((show z = φ 1 from h).symm ▸ hb one),zu⟩
  obtain ⟨y,hy,hne⟩ := hnt.exists_ne (φ 1)
  exact sub (all hne) hy

end Quadrisecants.Face
