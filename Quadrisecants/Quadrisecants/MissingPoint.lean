import Mathlib.Geometry.Manifold.Instances.Sphere

/-! A compact family of uniquely parametrized points cannot contain a simple circle. -/

namespace Quadrisecants.Separator

open Set

private abbrev Rim := ↥(Metric.sphere (0 : ℂ) 1)

private theorem no_injection (k : Rim → ℝ) (hc : Continuous k)
    (hi : Function.Injective k) : False := by
  have hp (x : Rim) : IsPreconnected ({x}ᶜ : Set Rim) := by
    have hnorm : ‖(x : ℂ)‖ = 1 := by simp
    let e := stereographic hnorm
    have ht : IsPreconnected e.target := by
      rw [stereographic_target]
      exact isPreconnected_univ
    have hs := ht.image e.symm e.continuousOn_symm
    rw [e.symm_image_target_eq_source, stereographic_source] at hs
    exact hs
  -- An intermediate value persists even after deleting its unique preimage.
  have impossible {x y z : Rim} (hx : x ≠ z) (hy : y ≠ z) (hlt : k x < k y) : False := by
    obtain ⟨c, hxc, hcy⟩ := exists_between hlt
    have hmem : c ∈ Icc (k x) (k y) := ⟨hxc.le, hcy.le⟩
    obtain ⟨m, _, hm⟩ := (hp z).intermediate_value (a := x) (b := y) hx hy hc.continuousOn hmem
    have hxm : x ≠ m := fun e => hxc.ne ((congrArg k e).trans hm)
    have hym : y ≠ m := fun e => hcy.ne ((congrArg k e).trans hm).symm
    obtain ⟨w, hw, hw'⟩ :=
      (hp m).intermediate_value (a := x) (b := y) hxm hym hc.continuousOn hmem
    exact hw (hi (hw'.trans hm.symm))
  let x : Rim := ⟨1, by simp⟩
  let y : Rim := ⟨-1, by simp⟩
  let z : Rim := ⟨Complex.I, by simp⟩
  have hxz : x ≠ z := by
    intro h
    have hr := congrArg (fun q : Rim => (q : ℂ).re) h
    simp [x, z] at hr
  have hyz : y ≠ z := by
    intro h
    have hr := congrArg (fun q : Rim => (q : ℂ).re) h
    simp [y, z] at hr
  have hxy : x ≠ y := by
    intro h
    have hr := congrArg (fun q : Rim => (q : ℂ).re) h
    norm_num [x, y] at hr
  rcases lt_or_gt_of_ne (hi.ne hxy) with he | he
  · exact impossible hxz hyz he
  · exact impossible hyz hxz he

theorem missing_point {X : Type*} [TopologicalSpace X] [T2Space X]
    (f : ℝ → X) {A : Set ℝ} (hA : IsCompact A) (hc : ContinuousOn f A)
    {C : Set X} (hC : IsCompact C) (hs : C ⊆ f '' A) (hi : InjOn f (A ∩ f ⁻¹' C))
    (g : ℂ → X) (hg : ContinuousOn g (Metric.sphere (0 : ℂ) 1))
    (hgi : InjOn g (Metric.sphere (0 : ℂ) 1)) :
    ∃ z ∈ Metric.sphere (0 : ℂ) 1, g z ∉ C := by
  by_contra! hall
  let K := A ∩ f ⁻¹' C
  have hk : IsCompact K := hA.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hA.isClosed hC.isClosed) inter_subset_left
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have hfk : ContinuousOn f K := hc.mono inter_subset_left
  have he := hfk.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hi x.2 y.2 h))
  have ex (z : Rim) : ∃ t : K, f t = g z := by
    have hz := hall z z.2
    obtain ⟨t, ht, hft⟩ := hs hz
    exact ⟨⟨t, ht, show f t ∈ C from hft.symm ▸ hz⟩, hft⟩
  choose k hk' using ex
  have hkcont : Continuous k := by
    apply he.toIsEmbedding.continuous_iff.mpr
    have hh : K.domRestrict f ∘ k = (Metric.sphere (0 : ℂ) 1).domRestrict g := funext hk'
    rw [hh]
    exact hg.domRestrict
  apply no_injection (fun z => (k z : ℝ)) hkcont.subtype_val
  intro z w heq
  apply Subtype.ext
  exact hgi z.2 w.2 ((hk' z).symm.trans ((congrArg f heq).trans (hk' w)))

end Quadrisecants.Separator
