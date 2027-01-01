import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! Moving the omitted point of a complex chart by translation and inversion. -/

namespace Quadrisecants.Face

open Set Filter
open scoped Topology OnePoint

private theorem inversion :
    ∃ J : OnePoint ℂ ≃ₜ OnePoint ℂ,
      J ∞ = (↑(0 : ℂ) : OnePoint ℂ) ∧ J (0 : ℂ) = ∞ ∧
      ∀ z : ℂ, z ≠ 0 → J z = (↑z⁻¹ : OnePoint ℂ) := by
  classical
  let g (z : ℂ) : OnePoint ℂ := if z = 0 then ∞ else ↑z⁻¹
  let j (x : OnePoint ℂ) := x.elim (↑(0 : ℂ) : OnePoint ℂ) g
  have hzero : j (0 : ℂ) = ∞ := by simp [j, g]
  have hn (z : ℂ) (hz : z ≠ 0) : j z = (↑z⁻¹ : OnePoint ℂ) := by simp [j, g, hz]
  have hinv : Function.Involutive j := by
    change ∀ x, j (j x) = x
    rw [OnePoint.forall]
    refine ⟨hzero, ?_⟩
    intro z
    by_cases hz : z = 0
    · rw [hz, hzero]
      rfl
    rw [hn z hz, hn _ (inv_ne_zero hz), inv_inv]
  have hc : Continuous j := by
    apply (OnePoint.continuous_iff j).mpr
    constructor
    · have ht : Tendsto Inv.inv (coclosedCompact ℂ) (𝓝 (0 : ℂ)) := by
        rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
        exact tendsto_inv₀_cobounded
      apply (OnePoint.continuous_coe.continuousAt.tendsto.comp ht).congr'
      have ha : ∀ᶠ z : ℂ in coclosedCompact ℂ, z ≠ 0 := by
        rw [coclosedCompact_eq_cocompact]
        exact isCompact_singleton.compl_mem_cocompact
      exact ha.mono (fun z hz => (hn z hz).symm)
    · apply continuous_iff_continuousAt.mpr
      intro z
      by_cases hz : z = 0
      · subst z
        apply continuousAt_iff_punctured_nhds.mpr
        rw [hzero]
        have ht : Tendsto Inv.inv (𝓝[≠] (0 : ℂ)) (coclosedCompact ℂ) := by
          rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
          exact tendsto_inv₀_nhdsNE_zero
        apply (OnePoint.tendsto_coe_infty.comp ht).congr'
        exact eventually_mem_nhdsWithin.mono (fun x hx => (hn x hx).symm)
      change Tendsto (fun x : ℂ => j x) (𝓝 z) (𝓝 (j z))
      rw [hn z hz]
      apply (OnePoint.continuous_coe.continuousAt.tendsto.comp
        (continuousAt_inv₀ hz).tendsto).congr'
      exact (eventually_ne_nhds hz).mono (fun x hx => (hn x hx).symm)
  exact ⟨⟨⟨j, j, hinv, hinv⟩, hc, hc⟩, rfl, hzero, hn⟩

theorem inversion_chart {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    {o w : S} (hwo : w ≠ o) (e : ({o}ᶜ : Set S) ≃ₜ ℂ) :
    ∃ f : ({w}ᶜ : Set S) ≃ₜ ℂ, f ⟨o, hwo.symm⟩ = 0 ∧
      ∀ x : S, ∀ hxo : x ≠ o, ∀ hxw : x ≠ w,
        f ⟨x, hxw⟩ = (e ⟨x, hxo⟩ - e ⟨w, hwo⟩)⁻¹ := by
  let a := e ⟨w, hwo⟩
  let b : ℂ ≃ₜ ({o}ᶜ : Set S) := (Homeomorph.addRight a).trans e.symm
  let i : ℂ → S := Subtype.val ∘ b
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal.comp b.isEmbedding
  have hr : range i = {o}ᶜ := by
    rw [show i = Subtype.val ∘ b from rfl, range_comp, b.surjective.range_eq,
      image_univ, Subtype.range_coe]
  let d := OnePoint.equivOfIsEmbeddingOfRangeEq o i hi hr
  obtain ⟨J, hinf, hzero, hinv⟩ := inversion
  let H := J.trans d
  have ho : H (0 : ℂ) = o := by
    change d (J (0 : ℂ)) = o
    rw [hzero]
    rfl
  have hw : H ∞ = w := by
    change d (J ∞) = w
    rw [hinf]
    change (e.symm (0 + a)).val = w
    simp [a]
  let k : ℂ → S := H ∘ (↑)
  have hk : Topology.IsEmbedding k := H.isEmbedding.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have hkr : range k = {w}ᶜ := by
    ext x
    change (∃ z : ℂ, H z = x) ↔ x ≠ w
    constructor
    · rintro ⟨z, rfl⟩ heq
      exact OnePoint.coe_ne_infty z (H.injective (heq.trans hw.symm))
    · intro hx
      have hne : H.symm x ≠ ∞ := fun h => hx ((H.apply_symm_apply x).symm.trans
        ((congrArg H h).trans hw))
      obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hne
      exact ⟨z, (congrArg H hz).trans (H.apply_symm_apply x)⟩
  let q := hk.toHomeomorph.trans (Homeomorph.setCongr hkr)
  have hq (x : S) (hx : x ≠ w) (z : ℂ) (h : H z = x) : q.symm ⟨x, hx⟩ = z := by
    apply q.injective
    rw [q.apply_symm_apply]
    exact Subtype.ext h.symm
  refine ⟨q.symm, hq o hwo.symm 0 ho, ?_⟩
  intro x hxo hxw
  have hn : e ⟨x, hxo⟩ - a ≠ 0 := sub_ne_zero.mpr
    (fun h => hxw (congrArg Subtype.val (e.injective h)))
  apply hq
  change d (J ((e ⟨x, hxo⟩ - a)⁻¹ : ℂ)) = x
  rw [hinv _ (inv_ne_zero hn), inv_inv]
  change (e.symm ((e ⟨x, hxo⟩ - a) + a)).val = x
  simp

end Quadrisecants.Face
