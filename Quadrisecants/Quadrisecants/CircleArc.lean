import Mathlib.Geometry.Manifold.Instances.Sphere

namespace Quadrisecants.Separator

open Set Metric

private theorem punctured_circle (z : sphere (0 : ℂ) 1) :
    ∃ e : OpenPartialHomeomorph (sphere (0 : ℂ) 1) ℝ,
      e.source = {z}ᶜ ∧ e.target = univ := by
  let _ : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨(stereographic' 1 z).trans L.toHomeomorph.toOpenPartialHomeomorph,
    by simp, by simp⟩

/-- A compact proper subset of a simple closed curve lies inside an open
arc whose complement on the curve is compact. The closed arc and the
complement may share their endpoints. -/
theorem circle_arc {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    (g : ℂ → X) (hg : ContinuousOn g (sphere (0 : ℂ) 1)) (hi : InjOn g (sphere (0 : ℂ) 1))
    (hC : IsCompact C) (hs : C ⊆ g '' sphere (0 : ℂ) 1)
    (hm : ∃ z ∈ sphere (0 : ℂ) 1, g z ∉ C) :
    ∃ (a : ℝ → X) (u v : ℝ) (F : Set X), u < v ∧ ContinuousOn a (Icc u v) ∧
      InjOn a (Icc u v) ∧ IsCompact F ∧ Disjoint C F ∧ C ⊆ a '' Ioo u v ∧
      Disjoint (a '' Ioo u v) F ∧ g '' sphere (0 : ℂ) 1 = a '' Icc u v ∪ F := by
  let S := sphere (0 : ℂ) 1
  let _ : CompactSpace ↥S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let G : S → X := fun z => g z
  have cg : Continuous G := continuousOn_iff_continuous_domRestrict.mp hg
  have ig : Function.Injective G := fun _ _ h => Subtype.ext (hi (Subtype.property _)
    (Subtype.property _) h)
  obtain ⟨z, hz, hmiss⟩ := hm
  obtain ⟨e, hsrc, htgt⟩ := punctured_circle ⟨z, hz⟩
  have hsub : G ⁻¹' C ⊆ e.source := by
    rw [hsrc]
    rintro w hw rfl
    exact hmiss hw
  have hk : IsCompact (e '' (G ⁻¹' C)) :=
    (hC.isClosed.preimage cg).isCompact.image_of_continuousOn (e.continuousOn.mono hsub)
  obtain ⟨R, hR, hb⟩ := hk.isBounded.exists_pos_norm_lt
  let a := G ∘ e.symm
  let U := e.symm '' Ioo (-R) R
  have hu : IsOpen U :=
    e.isOpen_image_symm_of_subset_target isOpen_Ioo (by rw [htgt]; exact subset_univ _)
  let F := G '' Uᶜ
  have hcov : C ⊆ a '' Ioo (-R) R := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := hs hx
    let p : S := ⟨w, hw⟩
    have hp : p ∈ G ⁻¹' C := hx
    have hbound := hb _ (mem_image_of_mem e hp)
    rw [Real.norm_eq_abs] at hbound
    refine ⟨_, abs_lt.mp hbound, ?_⟩
    exact congrArg G (e.left_inv (hsub hp))
  have hd : Disjoint (a '' Ioo (-R) R) F := by
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨p, hp, he⟩
    exact hp ⟨t, ht, (ig he).symm⟩
  have ht : Icc (-R) R ⊆ e.target := by rw [htgt]; exact subset_univ _
  refine ⟨a, -R, R, F, neg_lt_self hR, cg.comp_continuousOn (e.continuousOn_symm.mono ht),
    ig.injOn.comp (e.symm.injOn.mono ht) (mapsTo_univ _ _), hu.isClosed_compl.isCompact.image cg,
    hd.mono_left hcov, hcov, hd, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    let p : S := ⟨w, hw⟩
    by_cases hp : p ∈ U
    · obtain ⟨t, ht, he⟩ := hp
      exact Or.inl ⟨t, Ioo_subset_Icc_self ht, congrArg G he⟩
    · exact Or.inr ⟨p, hp, rfl⟩
  · rintro _ (⟨t, _, rfl⟩ | ⟨p, _, rfl⟩)
    · exact ⟨_, (e.symm t).property, rfl⟩
    · exact ⟨_, p.property, rfl⟩

end Quadrisecants.Separator
