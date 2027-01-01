import Quadrisecants.Reparam
import Quadrisecants.Sides
import Quadrisecants.Normalize

/-!
# Opposite sides at the base of a planar arc

Apply the same straightening hypothesis first to the given arc and
then to its extension by the separator. Keep the order of the two
original approaches, even when the second one enters at a lower angle.
-/
namespace Quadrisecants.Slit
open Set

variable {a l u r b : ℝ} {h : ℝ → ℂ}

theorem approach_signs (hs : Straightening) (ha : a < l) (hlr : l < r) (hb : r < b)
    (hc : ContinuousOn h (Icc a b)) (hl : h l = 0) (hr : h r = 0)
    (hn : ∀ s ∈ Ico a l, h s ∉ baseSegment) (hm : ∀ t ∈ Ioc r b, h t ∉ baseSegment)
    (hd : Disjoint (h '' Ico a l) (h '' Ioc r b)) :
    ∃ (H : ℂ ≃ₜ ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ z ∈ baseSegment, H z = z) ∧
      ∃ x ∈ Ico a l, ∃ y ∈ Ioc r b,
      (∀ s ∈ Ico x l, 0 < σ * (H (h s)).im) ∧ ∀ t ∈ Ioc r y, σ * (H (h t)).im < 0 := by
  let γ := h ∘ aff a l
  let η := h ∘ aff b r
  have cg : ContinuousOn γ (Icc 0 1) :=
    hc.comp (aff_cont a l).continuousOn ((aff_mapsTo_left ha).mono_right
      (Icc_subset_Icc_right (hlr.trans hb).le))
  have ce : ContinuousOn η (Icc 0 1) :=
    hc.comp (aff_cont b r).continuousOn ((aff_mapsTo_right hb).mono_right
      (Icc_subset_Icc_left (ha.trans hlr).le))
  have mg : MapsTo (aff a l) (Ico 0 1) (Ico a l) :=
    mapsTo_iff_image_subset.mpr (aff_left ha).subset
  have me : MapsTo (aff b r) (Ico 0 1) (Ioc r b) :=
    mapsTo_iff_image_subset.mpr (aff_right hb).subset
  have dis : Disjoint (γ '' Ico 0 1) (η '' Ico 0 1) := by
    rwa [show γ = h ∘ aff a l from rfl,show η = h ∘ aff b r from rfl,
      image_comp,image_comp,aff_left ha,aff_right hb]
  obtain ⟨H,σ,hσ,hf,x,hx,y,hy,hg,he⟩ := sides hs cg ce
    (by simp [γ,hl]) (by simp [η,hr]) (fun _ h => hn _ (mg h)) (fun _ h => hm _ (me h)) dis
  refine ⟨H,σ,hσ,hf,_,mg hx,_,me hy,?_,?_⟩
  · intro s h
    rw [← aff_left_tail ha hx] at h
    obtain ⟨v,hv,rfl⟩ := h
    exact hg v hv
  · intro t h
    rw [← aff_right_tail hb hy] at h
    obtain ⟨v,hv,rfl⟩ := h
    exact he v hv

theorem plane_signs (hs : Straightening) (ha : a < l) (hlu : l < u) (hur : u < r)
    (hb : r < b) (hc : ContinuousOn h (Icc a b)) (hi : InjOn h (Icc l u))
    (he : h l = h r) (hn : ∀ s ∈ Ico a l, h s ∉ h '' Icc l u)
    (hm : ∀ t ∈ Ioc r b, h t ∉ h '' Icc l u)
    (hd : Disjoint (h '' Ico a l) (h '' Ioc r b)) :
    ∃ (H : ℂ ≃ₜ ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      MapsTo (H ∘ h) (Icc l u) baseSegment ∧ ∃ x ∈ Ico a l, ∃ y ∈ Ioc r b,
      (∀ s ∈ Ico x l, 0 < σ * (H (h s)).im) ∧ ∀ t ∈ Ioc r y, σ * (H (h t)).im < 0 := by
  obtain ⟨F,h₀,hF⟩ := normalize hs hlu (hc.mono
    (Icc_subset_Icc ha.le (hur.trans hb).le)) hi
  change (F ∘ h) '' Icc l u = baseSegment at hF
  have miss (s : ℝ) (h' : h s ∉ h '' Icc l u) : (F ∘ h) s ∉ baseSegment := by
    rw [← hF]
    rintro ⟨t,ht,e⟩
    exact h' ⟨t,ht,F.injective e⟩
  have dis : Disjoint ((F ∘ h) '' Ico a l) ((F ∘ h) '' Ioc r b) := by
    rw [image_comp,image_comp]
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
    exact disjoint_left.mp hd hx (F.injective eq ▸ hy)
  obtain ⟨G,σ,hσ,hg,x,hx,y,hy,h',h''⟩ := approach_signs hs ha (hlu.trans hur) hb
    (F.continuous.comp_continuousOn hc) h₀ (by rw [Function.comp_apply,← he,h₀])
    (fun s h => miss s (hn _ h)) (fun t h => miss t (hm _ h)) dis
  refine ⟨F.trans G,σ,hσ,?_,x,hx,y,hy,h',h''⟩
  intro t ht
  have hm : F (h t) ∈ baseSegment := hF.subset (mem_image_of_mem _ ht)
  change G (F (h t)) ∈ baseSegment
  rwa [hg _ hm]

end Quadrisecants.Slit
