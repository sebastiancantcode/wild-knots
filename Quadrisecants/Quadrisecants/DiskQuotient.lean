import Quadrisecants.ConeDisk

/-! A boundary homeomorphism matching the identifications of two disk
presentations descends to an ambient homeomorphism fixing a chosen point. -/

namespace Quadrisecants.Double

open Set Metric

structure Presentation {X : Type*} [TopologicalSpace X] (A : Set X) where
  f : ℂ → X
  cont : ContinuousOn f (closedBall 0 1)
  interior : f '' ball 0 1 = Aᶜ
  inj : InjOn f (ball 0 1)
  boundary : f '' sphere 0 1 = A

variable {X : Type*} [TopologicalSpace X] {A B : Set X}

local notation "𝔻" => closedBall (0:ℂ) 1
local notation "𝕊" => sphere (0:ℂ) 1

private theorem Presentation.onto (M : Presentation A) :
    Function.Surjective (fun x : 𝔻 => M.f x) := by
  have full : M.f '' 𝔻 = univ := by
    rw [← ball_union_sphere,image_union,M.interior,M.boundary,compl_union_self]
  intro y
  obtain ⟨x,hx,he⟩ := full.symm.subset (mem_univ y)
  exact ⟨⟨x,hx⟩,he⟩

private theorem Presentation.edge (M : Presentation A) {x y : 𝔻} (hne : x ≠ y)
    (he : M.f x = M.f y) : (x : ℂ) ∈ 𝕊 := by
  have inside (z : 𝔻) : (z : ℂ) ∈ ball 0 1 ∪ 𝕊 := by rw [ball_union_sphere]; exact z.property
  rcases inside x with hx | hx
  · rcases inside y with hy | hy
    · exact (hne (Subtype.ext (M.inj hx hy he))).elim
    exact (M.interior.subset (mem_image_of_mem M.f hx) (M.boundary.subset ⟨y,hy,he.symm⟩)).elim
  exact hx

private def rim (z : 𝕊) : 𝔻 := ⟨z,sphere_subset_closedBall z.property⟩

private theorem match_fibers (M : Presentation A) (N : Presentation B)
    (h : ↥𝕊 ≃ₜ ↥𝕊) (hf : ∀ x y : 𝕊, M.f x = M.f y ↔ N.f (h x) = N.f (h y))
    (e : ↥𝔻 ≃ₜ ↥𝔻) (he : ∀ z : 𝕊, e (rim z) = rim (h z)) (x y : 𝔻) :
    M.f x = M.f y ↔ N.f (e x) = N.f (e y) := by
  by_cases hxy : x = y
  · rw [hxy]
    simp
  constructor
  · intro eq
    let a : 𝕊 := ⟨x,M.edge hxy eq⟩
    let b : 𝕊 := ⟨y,M.edge (Ne.symm hxy) eq.symm⟩
    change N.f (e (rim a)) = N.f (e (rim b))
    rw [he,he]
    exact (hf a b).mp eq
  · intro eq
    let a : 𝕊 := ⟨e x,N.edge (e.injective.ne hxy) eq⟩
    let b : 𝕊 := ⟨e y,N.edge (e.injective.ne (Ne.symm hxy)) eq.symm⟩
    have em (z : 𝕊) : e (rim (h.symm z)) = rim z := by rw [he,h.apply_symm_apply]
    have hx : rim (h.symm a) = x := e.injective (em a)
    have hy : rim (h.symm b) = y := e.injective (em b)
    rw [← hx,← hy]
    apply (hf (h.symm a) (h.symm b)).mpr
    rw [h.apply_symm_apply,h.apply_symm_apply]
    exact eq

private theorem descend [CompactSpace X] [T2Space X]
    {D : Type*} [TopologicalSpace D] [CompactSpace D] (f g : D → X)
    (cf : Continuous f) (cg : Continuous g) (sf : Function.Surjective f)
    (sg : Function.Surjective g) (hf : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ H : X ≃ₜ X, ∀ x, H (f x) = g x := by
  have quot : Topology.IsQuotientMap f := .of_surjective_continuous sf cf
  choose r hr using sf
  let F := g ∘ r
  have eq (x : D) : F (f x) = g x := (hf _ _).mp (hr _)
  have inj : Function.Injective F := by
    intro x y h
    exact (hr x).symm.trans (((hf _ _).mpr h).trans (hr y))
  have onto : Function.Surjective F := by
    intro y
    obtain ⟨x,rfl⟩ := sg y
    exact ⟨f x,eq x⟩
  have cF : Continuous F := quot.continuous_iff.mpr (cg.congr fun x => (eq x).symm)
  let E := Equiv.ofBijective F ⟨inj,onto⟩
  have ce : Continuous E := cF
  exact ⟨ce.homeoOfEquivCompactToT2,eq⟩

theorem presentation_equiv [CompactSpace X] [T2Space X] (M : Presentation A) (N : Presentation B)
    {o : X} (oa : o ∉ A) (ob : o ∉ B)
    (h : ↥𝕊 ≃ₜ ↥𝕊) (hf : ∀ x y : 𝕊, M.f x = M.f y ↔ N.f (h x) = N.f (h y)) :
    ∃ H : X ≃ₜ X, H o = o ∧ H '' A = B := by
  obtain ⟨x,hx,ex⟩ := M.interior.symm.subset oa
  obtain ⟨y,hy,ey⟩ := N.interior.symm.subset ob
  let p : 𝔻 := ⟨x,ball_subset_closedBall hx⟩
  let q : 𝔻 := ⟨y,ball_subset_closedBall hy⟩
  obtain ⟨e,ep,eh⟩ := extend_boundary h p q hx hy
  have edge (z : 𝕊) : e (rim z) = rim (h z) := Subtype.ext (eh _ z.property)
  obtain ⟨H,he⟩ := descend (fun z : 𝔻 => M.f z) ((fun z : 𝔻 => N.f z) ∘ e)
    M.cont.domRestrict (N.cont.domRestrict.comp e.continuous) M.onto (N.onto.comp e.surjective)
    (match_fibers M N h hf e edge)
  have pair (z : 𝕊) : H (M.f z) = N.f (h z) := by
    change H (M.f (rim z)) = N.f (rim (h z))
    rw [← edge]
    exact he (rim z)
  refine ⟨H,?_,Subset.antisymm ?_ ?_⟩
  · have ho : H (M.f p) = N.f (e p) := he p
    rw [ep,show M.f p = o from ex,show N.f q = o from ey] at ho
    exact ho
  · rintro _ ⟨z,hz,rfl⟩
    obtain ⟨u,hu,rfl⟩ := M.boundary.symm.subset hz
    exact N.boundary.subset ⟨_,(h ⟨u,hu⟩).property,(pair ⟨u,hu⟩).symm⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := N.boundary.symm.subset hz
    let t : 𝕊 := ⟨u,hu⟩
    refine ⟨M.f (h.symm t),M.boundary.subset ⟨_,(h.symm t).property,rfl⟩,?_⟩
    rw [pair,h.apply_symm_apply]

end Quadrisecants.Double
