import Quadrisecants.FaceTest
import Quadrisecants.Secant
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-! The inverse plane chart followed by positive radial scaling, in the
translated coordinates of the last secant deformation. -/

namespace Quadrisecants.Face

open Set Metric

/-- The chart inverse is open into the entire sphere because its range
omits just the one closed point. -/
theorem Plane.inverse_chart {X : Type*} [TopologicalSpace X] [T1Space X]
    {o : X} {σ : X → ℂ} (hp : Plane o σ) :
    ∃ p : ℂ → X, Continuous p ∧ Function.Injective p ∧ IsOpenMap p ∧
      ∀ v, v ≠ o → p (σ v) = v := by
  obtain ⟨e, he⟩ := hp
  refine ⟨Subtype.val ∘ e.symm, continuous_subtype_val.comp e.symm.continuous,
    Subtype.val_injective.comp e.symm.injective,
    isOpen_compl_singleton.isOpenMap_subtype_val.comp e.symm.isOpenMap, ?_⟩
  intro v hv
  rw [Function.comp_apply, he v hv, e.symm_apply_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive radius and an open map into the sphere give open images
in the ambient space. -/
theorem polar_model_open {p : ℂ → sphere (0 : E) 1} (hp : IsOpenMap p)
    (W : Set (ℂ × ℝ)) (hw : W ⊆ {v : ℂ × ℝ | -1 < v.2}) (ho : IsOpen W) :
    IsOpen (Secant.model (fun z => (p z : E)) '' W) := by
  let shift : ℂ × Ioi (0 : ℝ) → ℂ × ℝ := fun v => (v.1, (v.2 : ℝ) - 1)
  have hs : Continuous shift :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).sub continuous_const)
  have sub : W ⊆ range shift := by
    rintro ⟨x, z⟩ hx
    have hz : -1 < z := hw hx
    exact ⟨(x, ⟨1 + z, show 0 < 1 + z by linarith⟩), Prod.ext rfl
      (show 1 + z - 1 = z by ring)⟩
  have radial : IsOpenMap (fun v : ℂ × Ioi (0 : ℝ) =>
      (v.2 : ℝ) • (p v.1 : E) - (p 0 : E)) := by
    have op : IsOpenMap (Subtype.val : ({0}ᶜ : Set E) → E) :=
      isOpen_compl_singleton.isOpenMap_subtype_val
    exact (Homeomorph.subRight (p 0 : E)).isOpenMap.comp
      (op.comp ((homeomorphUnitSphereProd E).symm.isOpenMap.comp (hp.prodMap .id)))
  have eq : Secant.model (fun z => (p z : E)) ∘ shift =
      fun v : ℂ × Ioi (0 : ℝ) => (v.2 : ℝ) • (p v.1 : E) - (p 0 : E) := by
    funext v
    simp only [Function.comp_apply, shift, Secant.model]
    rw [show 1 + ((v.2 : ℝ) - 1) = v.2 by ring]
  rw [← image_preimage_eq_of_subset sub, ← image_comp, eq]
  exact radial _ (ho.preimage hs)

/-- The final secant model is an open embedding on the half-space of
positive radii, with the origin mapped to the origin. -/
theorem Plane.polar_chart {o : sphere (0 : E) 1} {σ : sphere (0 : E) 1 → ℂ}
    (hp : Plane o σ) :
    ∃ ψ : ℂ → E, Continuous ψ ∧ Function.Injective ψ ∧ (∀ z, ‖ψ z‖ = 1) ∧
      (∀ v, v ≠ o → ψ (σ v) = (v : E)) ∧ Continuous (Secant.model ψ) ∧
      InjOn (Secant.model ψ) {v : ℂ × ℝ | -1 < v.2} ∧
      (∀ W ⊆ {v : ℂ × ℝ | -1 < v.2}, IsOpen W → IsOpen (Secant.model ψ '' W)) ∧
      Secant.model ψ 0 = 0 := by
  obtain ⟨p, cp, ip, op, inv⟩ := hp.inverse_chart
  let ψ : ℂ → E := fun z => p z
  have cψ : Continuous ψ := continuous_subtype_val.comp cp
  have iψ : Function.Injective ψ := Subtype.val_injective.comp ip
  have nψ : ∀ z, ‖ψ z‖ = 1 := fun z => mem_sphere_zero_iff_norm.mp (p z).property
  refine ⟨ψ, cψ, iψ, nψ, fun v hv => congrArg Subtype.val (inv v hv), ?_,
    Secant.model_injective iψ nψ, polar_model_open op, Secant.model_zero ψ⟩
  exact ((continuous_const.add continuous_snd).smul (cψ.comp continuous_fst)).sub continuous_const

end Quadrisecants.Face
