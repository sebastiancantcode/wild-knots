import Quadrisecants.CutDescent
import Quadrisecants.CutRestrict

/-!
# Factor the surviving coordinates through the image group
-/

namespace Quadrisecants.CutLabels
open Projective
noncomputable section

variable {G P : Type*} [Group G] [Group P]

theorem factor {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {r : P →* R} {φ : G →* P} (sur : Function.Surjective φ) {z : G → M}
    (hz : Crossed (r.comp φ) z) (eq : ∀ a b, φ a = φ b → z a = z b) :
    ∃ δ : P → M, Crossed r δ ∧ ∀ g, δ (φ g) = z g := by
  obtain ⟨s, hs⟩ := sur.hasRightInverse
  refine ⟨fun h => z (s h), ?_, fun g => eq _ _ (hs _)⟩
  intro a b
  have e : φ (s (a * b)) = φ (s a * s b) := by rw [map_mul, hs, hs, hs]
  dsimp only
  rw [eq _ _ e, hz, MonoidHom.comp_apply, hs]

variable {S O : Type*} [Group S] [Group O]
  {φ : G →* P} {ψ : O →* P} {i : S →* G} {j : S →* O}

theorem descend_cut (agree : φ.comp i = ψ.comp j)
    (glue : Glues φ ψ i j (G →₀ MonoidAlgebra ℚ P))
    {z : G → G →₀ MonoidAlgebra ℚ P} (hz : Crossed (rho φ) z)
    (L : Finset G) (surf : ∀ s, i s ∈ Subgroup.closure (L : Set G)) :
    ∃ δ : φ.range → G →₀ MonoidAlgebra ℚ φ.range,
      Crossed (MonoidAlgebra.of ℚ φ.range) δ ∧
        ∀ g, δ (φ.rangeRestrict g) = D (zH φ z) L g := by
  have hd := D_crossed (zH_crossed hz) L
  apply factor φ.rangeRestrict_surjective hd
  have hc : Crossed (rho φ) (fun g => incl φ (D (zH φ z) L g)) := by
    intro a b
    dsimp only
    rw [hd, map_add, incl_smul]
  intro a b e
  apply incl_injective φ
  exact constant_on_fibers φ ψ i j agree glue (MonoidAlgebra.of ℚ P) hc
    (fun s => by rw [D_closure (zH_crossed hz) (surf s), map_zero])
    (congrArg Subtype.val e)

end
end Quadrisecants.CutLabels
