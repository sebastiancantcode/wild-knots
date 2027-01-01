import Mathlib.Geometry.Manifold.Instances.Sphere

/-! A simple arc on the unit sphere misses a pole, so a single stereographic
chart carries the whole arc into the complex plane. -/

namespace Quadrisecants.Slit

open Set

private theorem arc_misses_point {X : Type*} [TopologicalSpace X] [T2Space X]
    (hp : ∀ x : X, IsPreconnected ({x}ᶜ : Set X)) {l u : ℝ} (hlu : l < u)
    (h : ℝ → X) (hc : ContinuousOn h (Icc l u)) (hi : InjOn h (Icc l u)) :
    ∃ x : X, x ∉ h '' Icc l u := by
  obtain ⟨m,hl,hu⟩ := exists_between hlu
  have hm : m ∈ Icc l u := ⟨hl.le,hu.le⟩
  have hlm : Icc l m ⊆ Icc l u := Icc_subset_Icc_right hu.le
  have hmu : Icc m u ⊆ Icc l u := Icc_subset_Icc_left hl.le
  have hL := (isCompact_Icc.image_of_continuousOn (hc.mono hlm)).isClosed
  have hR := (isCompact_Icc.image_of_continuousOn (hc.mono hmu)).isClosed
  by_contra! hall
  have cover : ({h m}ᶜ : Set X) ⊆ (h '' Icc l m) ∪ (h '' Icc m u) := by
    intro x _
    obtain ⟨t,ht,rfl⟩ := hall x
    rcases le_total t m with htm | hmt
    · exact Or.inl ⟨t,⟨ht.1,htm⟩,rfl⟩
    · exact Or.inr ⟨t,⟨hmt,ht.2⟩,rfl⟩
  have hleft : h l ≠ h m := fun e => hl.ne (hi (left_mem_Icc.mpr hlu.le) hm e)
  have hright : h u ≠ h m := fun e => hu.ne' (hi (right_mem_Icc.mpr hlu.le) hm e)
  obtain ⟨x,hx,⟨s,hs,es⟩,⟨t,ht,et⟩⟩ :=
    isPreconnected_closed_iff.mp (hp (h m)) _ _ hL hR cover
      ⟨h l,hleft,l,left_mem_Icc.mpr hl.le,rfl⟩
      ⟨h u,hright,u,right_mem_Icc.mpr hu.le,rfl⟩
  have est := hi (hlm hs) (hmu ht) (es.trans et.symm)
  have esm := hs.2.antisymm (ht.1.trans est.ge)
  exact hx (es.symm.trans (congrArg h esm))

theorem sphere_plane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3) {l u : ℝ} (hlu : l < u)
    (h : ℝ → Metric.sphere (0:E) 1) (hc : ContinuousOn h (Icc l u))
    (hi : InjOn h (Icc l u)) :
    ∃ e : OpenPartialHomeomorph (Metric.sphere (0:E) 1) ℂ,
      e.target = Set.univ ∧ Set.MapsTo h (Icc l u) e.source := by
  let _ : Fact (Module.finrank ℝ E = 2 + 1) := ⟨hd⟩
  have hp (x : Metric.sphere (0:E) 1) : IsPreconnected ({x}ᶜ : Set (Metric.sphere (0:E) 1)) := by
    let e := stereographic' 2 x
    have ht : IsPreconnected e.target := by
      rw [stereographic'_target]
      exact isPreconnected_univ
    have hs := ht.image e.symm e.continuousOn_symm
    rwa [e.symm_image_target_eq_source, stereographic'_source] at hs
  obtain ⟨x,hx⟩ := arc_misses_point hp hlu h hc hi
  let f := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  refine ⟨(stereographic' 2 x).trans f.toOpenPartialHomeomorph, by simp, ?_⟩
  intro t ht
  have ne : h t ≠ x := fun e => hx ⟨t,ht,e⟩
  simp [ne]

end Quadrisecants.Slit
