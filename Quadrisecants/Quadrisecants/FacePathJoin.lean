import Quadrisecants.Face
import Quadrisecants.CompactLift

/-! The complement of a compact injective image of real parameters is path connected
in a space with a complex chart at every pole, even after deleting an extra point. -/

namespace Quadrisecants.Face

open Set

variable {S : Type*} [TopologicalSpace S] [T2Space S] {K : Set S}

private theorem chart_lpc (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    {v w : S} (hne : v ≠ w) : LocallyPathConnectedSpace S := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x U ho hx
  have other : ∃ y : S, x ≠ y := by
    by_cases h : x = v
    · exact ⟨w, h ▸ hne⟩
    · exact ⟨v, h⟩
  obtain ⟨y, hxy⟩ := other
  obtain ⟨e⟩ := charts y
  let D := ({y}ᶜ : Set S)
  let _ : LocallyPathConnectedSpace D := e.symm.locallyPathConnectedSpace
  let p : D := ⟨x, hxy⟩
  let V := (Subtype.val : D → S) ⁻¹' U
  have hop : IsOpen D := isClosed_singleton.isOpen_compl
  have hv : V ∈ nhds p := (ho.preimage continuous_subtype_val).mem_nhds (show p.val ∈ U from hx)
  have hm := hop.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr (pathComponentIn_mem_nhds hv)
  apply Filter.mem_of_superset hm
  rintro _ ⟨z, hz, rfl⟩
  have hj : JoinedIn V p z := hz
  exact (hj.map continuous_subtype_val.continuousOn).mono (image_preimage_subset _ _)

private def HasLifts (K : Set S) : Prop :=
  ∀ p : S → ℂ, ContinuousOn p K → (∀ x ∈ K, ‖p x‖ = 1) →
    ∃ f : S → ℝ, ContinuousOn f K ∧ ∀ x ∈ K, Complex.exp (f x * Complex.I) = p x

private theorem lifts_image {A : Set ℝ} (ha : IsCompact A) (g : ℝ → S)
    (hc : ContinuousOn g A) (hi : InjOn g A) (he : g '' A = K) :
    HasLifts K := by
  classical
  intro p hp hn
  have hm : MapsTo g A K := fun t ht => he ▸ mem_image_of_mem g ht
  obtain ⟨f, hf, harg⟩ := compact_lift ha (hp.comp hc hm) (fun t ht => hn _ (hm ht))
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp ha
  have h := hc.domRestrict.isClosedEmbedding (fun x y hxy => Subtype.ext (hi x.2 y.2 hxy))
  let e : A ≃ₜ K := h.toIsEmbedding.toHomeomorph.trans
    (.setCongr ((range_domRestrict g A).trans he))
  let F : S → ℝ := fun x => if hx : x ∈ K then f (e.symm ⟨x, hx⟩) else 0
  refine ⟨F, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hF : K.domRestrict F = A.domRestrict f ∘ e.symm := by
      funext x
      simp [F, x.property]
    rw [hF]
    exact hf.domRestrict.comp e.symm.continuous
  · intro x hx
    have hg : g (e.symm ⟨x, hx⟩) = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    simp only [F, dite_eq_left hx, harg _ (e.symm ⟨x, hx⟩).property, Function.comp_apply, hg]

private theorem lifts_extra (hk : IsClosed K) (hl : HasLifts K)
    {o : S} (ho : o ∉ K) : HasLifts (K ∪ {o}) := by
  classical
  intro p hp hn
  obtain ⟨f, hf, he⟩ := hl p (hp.mono subset_union_left) (fun x hx => hn x (Or.inl hx))
  let F := Function.update f o (p o).arg
  have ha (x : S) (hx : x ∈ K) : F x = f x :=
    Function.update_of_ne (show x ≠ o from fun h => ho (h ▸ hx)) _ _
  refine ⟨F, (hf.congr ha).union_of_isClosed (continuousOn_singleton F o)
    hk isClosed_singleton, ?_⟩
  intro x hx
  rcases hx with h | h
  · rw [ha x h, he x h]
  · obtain rfl : x = o := h
    have harg := Complex.norm_mul_exp_arg_mul_I (p x)
    simpa [F, hn x (Or.inr rfl)] using harg

variable [CompactSpace S]

private theorem joined_of_lifts (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (hk : IsClosed K) (hl : HasLifts K) {v w : S} (hv : v ∉ K) (hw : w ∉ K) :
    JoinedIn Kᶜ v w := by
  classical
  by_cases hne : v = w
  · subst w
    exact JoinedIn.refl hv
  obtain ⟨d⟩ := charts w
  let e := d.trans (Homeomorph.addRight (-d ⟨v, hne⟩))
  have he : e ⟨v, hne⟩ = 0 := add_neg_cancel _
  let j : S → ({w}ᶜ : Set S) := fun x => if h : x ≠ w then ⟨x, h⟩ else ⟨v, hne⟩
  have hj (x : S) (hx : x ∈ K) : (j x).val = x := by
    have h : x ≠ w := fun h => hw (h ▸ hx)
    simp [j, h]
  have hjc : ContinuousOn j K :=
    Topology.IsEmbedding.subtypeVal.continuousOn_iff.mpr (continuousOn_id.congr hj)
  have hc := e.continuous.comp_continuousOn hjc
  have hn (x : S) (hx : x ∈ K) : e (j x) ≠ 0 := by
    intro h
    have hvx : v = x := (congrArg Subtype.val (e.injective (he.trans h.symm))).trans (hj x hx)
    exact hv (hvx.symm ▸ hx)
  let p : S → ℂ := fun x => NormedSpace.normalize (e (j x))
  have hp : ContinuousOn p K :=
    (hc.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr (hn x hx))).smul hc
  obtain ⟨f, hf, ha⟩ := hl p hp (fun x hx => NormedSpace.norm_normalize (hn x hx))
  have hmem : w ∈ connectedComponentIn Kᶜ v := by
    apply same_face hk hv hw hne e he f hf
    intro x hx hxw
    simpa [p, j, hxw] using ha x hx
  let _ := chart_lpc charts hne
  have hpc := (hk.isOpen_compl.connectedComponentIn (x := v)).isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hv)
  exact (hpc.joinedIn v (mem_connectedComponentIn hv) w hmem).mono
    (connectedComponentIn_subset _ _)

/-- An injective image of compact real parameters cannot block a path. -/
theorem joined_compl (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (hk : IsCompact K) {A : Set ℝ} (ha : IsCompact A) (g : ℝ → S)
    (hc : ContinuousOn g A) (hi : InjOn g A) (he : g '' A = K)
    {v w : S} (hv : v ∉ K) (hw : w ∉ K) : JoinedIn Kᶜ v w :=
  joined_of_lifts charts hk.isClosed (lifts_image ha g hc hi he) hv hw

/-- One extra isolated point can also be avoided. -/
theorem joined_compl_extra (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (hk : IsCompact K) {A : Set ℝ} (ha : IsCompact A) (g : ℝ → S)
    (hc : ContinuousOn g A) (hi : InjOn g A) (he : g '' A = K)
    {v w o : S} (hv : v ∉ K) (hw : w ∉ K) (ho : o ∉ K) (hvo : v ≠ o) (hwo : w ≠ o) :
    JoinedIn (K ∪ {o})ᶜ v w :=
  joined_of_lifts charts (hk.isClosed.union isClosed_singleton)
    (lifts_extra hk.isClosed (lifts_image ha g hc hi he) ho)
    (fun h => h.elim hv hvo) (fun h => h.elim hw hwo)

end Quadrisecants.Face
