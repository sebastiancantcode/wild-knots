import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Path

namespace Quadrisecants.Jordan

open Set

/-- Moving the pole along the path deforms the original coordinate on
the complement of the path to the constant value at `x₀`. The inversion
chart gives a continuous formula even at visits to `w`. -/
theorem path_of_poles {S : Type*} [TopologicalSpace S] {v w : S}
    (hvw : v ≠ w) (e : ({w}ᶜ : Set S) ≃ₜ ℂ) (he : e ⟨v, hvw⟩ = 0)
    (σ : S → ℂ) (hs : ∀ x : S, ∀ hx : x ≠ w, σ x = e ⟨x, hx⟩)
    (p : Path v w) (x₀ : S) (hx₀ : x₀ ∉ range p)
    (j : ({x₀}ᶜ : Set S) ≃ₜ ℂ)
    (jw : j ⟨w, fun h => hx₀ (h ▸ p.target_mem_range)⟩ = 0)
    (hj : ∀ x : S, ∀ _hxw : x ≠ w, ∀ hx : x ≠ x₀,
      j ⟨x, hx⟩ = (σ x - σ x₀)⁻¹) :
    ∃ H : unitInterval × ↥((range p)ᶜ : Set S) → ℂ, Continuous H ∧
      (∀ t, H t ≠ 0) ∧ (∀ x, H (0, x) = σ x) ∧ (∀ x, H (1, x) = σ x₀) := by
  let U := (range p)ᶜ
  have hw : x₀ ≠ w := fun h => hx₀ (h.symm ▸ p.target_mem_range)
  have hv : v ≠ x₀ := fun h => hx₀ (h ▸ p.source_mem_range)
  have hz : σ x₀ ≠ 0 := by
    rw [hs x₀ hw, ← he]
    exact fun h => hv (congrArg Subtype.val (e.injective h.symm))
  have hmiss (x : U) : x.val ≠ w := fun h => x.property (h.symm ▸ p.target_mem_range)
  have cs : Continuous (fun x : U => σ x) := by
    have c : Continuous (fun x : U => e ⟨x, hmiss x⟩) :=
      e.continuous.comp (continuous_subtype_val.subtype_mk _)
    exact c.congr fun x => (hs x (hmiss x)).symm
  have hp (t : unitInterval) : p t ≠ x₀ := fun h => hx₀ ⟨t, h⟩
  let J := fun t => j ⟨p t, hp t⟩
  have cj : Continuous J := j.continuous.comp (p.continuous.subtype_mk _)
  have hj₀ : J 0 = (-σ x₀)⁻¹ := by
    have eq : J 0 = j ⟨v, hv⟩ := congrArg j (Subtype.ext p.source)
    rw [eq, hj v hvw hv, hs v hvw, he, zero_sub]
  have hj₁ : J 1 = 0 := (congrArg j (Subtype.ext p.target)).trans jw
  let H := fun q : unitInterval × U => σ x₀ * (1 - (σ q.2 - σ x₀) * J q.1)
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · exact continuous_const.mul (continuous_const.sub
      (((cs.comp continuous_snd).sub continuous_const).mul (cj.comp continuous_fst)))
  · rintro ⟨t, x⟩
    refine mul_ne_zero hz (sub_ne_zero.mpr ?_)
    intro h
    have hx : x.val ≠ x₀ := by
      intro heq
      change 1 = (σ x - σ x₀) * J t at h
      rw [heq, sub_self, zero_mul] at h
      exact one_ne_zero h
    have eq : j ⟨p t, hp t⟩ = j ⟨x, hx⟩ := by
      rw [hj _ (hmiss x) hx]
      exact eq_inv_of_mul_eq_one_right h.symm
    exact x.property ⟨t, congrArg Subtype.val (j.injective eq)⟩
  · intro x
    change σ x₀ * (1 - (σ x - σ x₀) * J 0) = σ x
    rw [hj₀, inv_neg, mul_neg, sub_neg_eq_add, ← div_eq_mul_inv, ← div_self hz,
      ← add_div, add_sub_cancel, mul_div_cancel₀ _ hz]
  · intro x
    change σ x₀ * (1 - (σ x - σ x₀) * J 1) = σ x₀
    rw [hj₁, mul_zero, sub_zero, mul_one]

end Quadrisecants.Jordan
