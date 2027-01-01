import Quadrisecants.LiftedSplitFree
import Quadrisecants.LiftedSplitMap
import Quadrisecants.ConeContractsKernel
import Quadrisecants.CutPushout

/-!
# Mayer–Vietoris on the kernel periods

Lift the inside displacement on the surface by freeness. For each
kernel word choose the unique preimage of its inside class paired
with zero outside. Van Kampen produces this preimage and injectivity
on the surface cycles makes the resulting lift additive and equivariant.
-/

namespace Quadrisecants.LiftedSplit
open CutLabels Projective LiftedPaths
noncomputable section

universe u

variable {G J S Γ T : Type*} [Group G] [Group J] [Group S] [Group Γ]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
  (sq : φ.comp i = ψ.comp j)

local notation "R" => MonoidAlgebra ℚ Γ

theorem rho_one {h : G} (hh : φ h = 1) : rho φ h = 1 := by
  rw [rho, MonoidHom.comp_apply, hh, map_one]

theorem d_conj (g h : G) (hh : φ h = 1) :
    d (rho φ) (g * h * g⁻¹) = rho φ g • d (rho φ) h := by
  have e := crossed_d (rho φ) 1 1
  rw [one_mul, map_one, one_smul] at e
  have h1 : d (rho φ) 1 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
  rw [crossed_d, crossed_d, map_mul, rho_one hh, mul_one, add_right_comm,
    ← crossed_d, mul_inv_cancel, h1, zero_add]

/-- The map on the overlap before restricting to cycles. -/
theorem overlap (B : S ≃* FreeGroup T) :
    ∃ α : PG (rho (φ.comp i)) →ₗ[R] (G →₀ R),
      ∀ w, (relations (rho φ)).mkQ (α w) = (signed sq w).1 := by
  have h : Crossed (rho (φ.comp i)) (fun s => d (rho φ) (i s)) := by
    intro s t
    dsimp only
    rw [map_mul, crossed_d]
    rfl
  obtain ⟨z, hz, e⟩ := free_lift B h (relations (rho φ)).mkQ (relations (rho φ)).mkQ_surjective
  have eq : (relations (rho φ)).mkQ.comp (desc z hz) =
      (LinearMap.fst R _ _).comp (signed sq) := by
    apply hom_ext
    intro s
    rw [LinearMap.comp_apply, desc_d, e, LinearMap.comp_apply, signed_d, LinearMap.fst_apply]
  exact ⟨desc z hz, fun w => LinearMap.congr_fun eq w⟩

/-- Only the preimages of kernel words are needed. The construction
does not choose splittings on arbitrary noncycle classes. -/
theorem kernel_periods (B : S ≃* FreeGroup T) (inj : CycleInjective sq)
    (glue : Glues φ ψ i j (Quot sq)) : Nonempty (KernelPeriods φ) := by
  obtain ⟨α, hα⟩ := overlap sq B
  have pre (g : G) : ∃ w, φ g = 1 → signed sq w = (d (rho φ) g, 0) := by
    by_cases h : φ g = 1
    · obtain ⟨w, hw⟩ := kernel_preimage sq glue g h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun e => (h e).elim⟩
  choose w hw using pre
  refine ⟨⟨fun g => α (w g), ?_, ?_, ?_⟩⟩
  · intro g h hg hh
    have gh : φ (g * h) = 1 := by rw [map_mul, hg, hh, one_mul]
    have e : w (g * h) = w g + w h := by
      apply injective sq inj
      rw [hw _ gh, map_add, hw _ hg, hw _ hh, crossed_d, rho_one hg, one_smul,
        Prod.mk_add_mk, add_zero]
    rw [e, map_add]
  · intro g hg
    rw [hα, hw _ hg]
  · intro g h hh
    have gh : φ (g * h * g⁻¹) = 1 := by rw [map_mul, map_mul, hh, mul_one, map_inv, mul_inv_cancel]
    have e : w (g * h * g⁻¹) = rho φ g • w h := by
      apply injective sq inj
      rw [hw _ gh, map_smul, hw _ hh, d_conj g h hh]
      exact Prod.ext rfl (smul_zero _).symm
    rw [e, map_smul]

open CategoryTheory GrpCat in
/-- The surface group and its two inclusions may be arbitrary models
of the topological groups. Neither inclusion has to be injective. -/
theorem of_pushout {G J S Γ : Type u} [Group G] [Group J] [Group S] [Group Γ]
    {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
    (p : IsPushout (ofHom i) (ofHom j) (ofHom φ) (ofHom ψ))
    (B : S ≃* FreeGroup T) (inj : CycleInjective (agree_of_isPushout p)) :
    Nonempty (KernelPeriods φ) :=
  kernel_periods _ B inj (glues_of_isPushout p _)

end
end Quadrisecants.LiftedSplit
