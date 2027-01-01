import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# A chart for the ratio of two directions

Translate and rescale an inversion chart to put the first point at zero
while keeping the second as the omitted point.
-/

namespace Quadrisecants.Face

open Set

private theorem normalize_div (x y : ℂ) :
    NormedSpace.normalize (x / y) = NormedSpace.normalize x / NormedSpace.normalize y := by
  simp only [NormedSpace.normalize, Complex.real_smul, norm_div, Complex.ofReal_inv,
    Complex.ofReal_div, inv_div', div_mul_div_comm]

theorem ratio_chart {S : Type*} [TopologicalSpace S] {o w v : S} (hwo : w ≠ o)
    (e : ({o}ᶜ : Set S) ≃ₜ ℂ) (f : ({w}ᶜ : Set S) ≃ₜ ℂ)
    (hf : ∀ x : S, ∀ hxo : x ≠ o, ∀ hxw : x ≠ w,
      f ⟨x,hxw⟩ = (e ⟨x,hxo⟩ - e ⟨w,hwo⟩)⁻¹)
    (hvo : v ≠ o) (hvw : v ≠ w) :
    ∃ g : ({w}ᶜ : Set S) ≃ₜ ℂ, g ⟨v,hvw⟩ = 0 ∧
      ∀ x : S, ∀ hxo : x ≠ o, ∀ hxw : x ≠ w,
        NormedSpace.normalize (g ⟨x,hxw⟩) =
          NormedSpace.normalize (e ⟨x,hxo⟩ - e ⟨v,hvo⟩) /
          NormedSpace.normalize (e ⟨x,hxo⟩ - e ⟨w,hwo⟩) := by
  have ne (x : S) (hxo : x ≠ o) (hxw : x ≠ w) : e ⟨x,hxo⟩ - e ⟨w,hwo⟩ ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hxw (congrArg Subtype.val (e.injective h))
  have hc : e ⟨w,hwo⟩ - e ⟨v,hvo⟩ ≠ 0 := sub_ne_zero.mpr
    (sub_ne_zero.mp (ne v hvo hvw)).symm
  let g := (f.trans (Homeomorph.mulLeft₀ _ hc)).trans (Homeomorph.addLeft (1 : ℂ))
  have eval (x : S) (hxo : x ≠ o) (hxw : x ≠ w) :
      g ⟨x,hxw⟩ = (e ⟨x,hxo⟩ - e ⟨v,hvo⟩) / (e ⟨x,hxo⟩ - e ⟨w,hwo⟩) := by
    change 1 + (e ⟨w,hwo⟩ - e ⟨v,hvo⟩) * f ⟨x,hxw⟩ = _
    rw [hf x hxo hxw, ← div_eq_mul_inv, ← div_self (ne x hxo hxw), ← add_div,
      sub_add_sub_cancel]
  refine ⟨g, ?_, fun x hxo hxw ↦ ?_⟩
  · rw [eval v hvo hvw, sub_self, zero_div]
  · rw [eval x hxo hxw, normalize_div]

end Quadrisecants.Face
