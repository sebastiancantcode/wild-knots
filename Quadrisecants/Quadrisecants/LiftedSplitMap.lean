import Quadrisecants.CutDescent

/-!
# The signed overlap map in the universal presentations

For a commuting square S → G, S → J over Γ, use the module of
relative one-chains modulo boundaries on each group. The remaining
absolute one-cycles are the kernel of the endpoint boundary. The
outside map carries a minus sign.
-/

namespace Quadrisecants.LiftedSplit
open Projective CutLabels
noncomputable section

variable {G J S Γ : Type*} [Group G] [Group J] [Group S] [Group Γ]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
  (sq : φ.comp i = ψ.comp j)

local notation "R" => MonoidAlgebra ℚ Γ

def signed : PG (rho (φ.comp i)) →ₗ[R] PG (rho φ) × PG (rho ψ) :=
  desc (fun s => (d (rho φ) (i s), -d (rho ψ) (j s))) (by
    intro s t
    have e : rho (φ.comp i) s = rho ψ (j s) := by rw [sq]; rfl
    apply Prod.ext
    · change d (rho φ) (i (s*t)) = d (rho φ) (i s) + rho φ (i s) • d (rho φ) (i t)
      rw [map_mul, crossed_d]
    · change -d (rho ψ) (j (s*t)) = -d (rho ψ) (j s) + rho (φ.comp i) s • -d (rho ψ) (j t)
      rw [map_mul, crossed_d, e, smul_neg, neg_add])

theorem signed_d (s : S) :
    signed sq (d (rho (φ.comp i)) s) = (d (rho φ) (i s), -d (rho ψ) (j s)) := by
  unfold signed
  exact desc_d _ _ _

theorem boundary_signed (w : PG (rho (φ.comp i))) :
    boundary (rho φ) (signed sq w).1 = boundary (rho (φ.comp i)) w := by
  have eq : (boundary (rho φ)).comp ((LinearMap.fst R _ _).comp (signed sq)) =
      boundary (rho (φ.comp i)) := by
    apply hom_ext
    intro s
    rw [LinearMap.comp_apply, LinearMap.comp_apply, signed_d, LinearMap.fst_apply,
      boundary_d, boundary_d]
    rfl
  exact LinearMap.congr_fun eq w

/-- Injectivity is needed only on absolute cycles in the overlap. -/
def CycleInjective : Prop :=
  ∀ w, boundary (rho (φ.comp i)) w = 0 → signed sq w = 0 → w = 0

theorem injective (h : CycleInjective sq) : Function.Injective (signed sq) := by
  intro x y e
  have zero : signed sq (x - y) = 0 := by rw [map_sub, e, sub_self]
  apply sub_eq_zero.mp
  apply h _ _ zero
  rw [← boundary_signed sq, zero, Prod.fst_zero, map_zero]

abbrev Quot (sq : φ.comp i = ψ.comp j) :=
  (PG (rho φ) × PG (rho ψ)) ⧸ (signed sq).range

/-- Only van Kampen is needed for this part of exactness. Use the two
affine actions on the quotient by the signed overlap image. Equality on
the overlap extends the actions to Γ, so every lifted loop acts trivially. -/
theorem kernel_preimage (glue : Glues φ ψ i j (Quot sq)) (g : G) (hg : φ g = 1) :
    ∃ w, signed sq w = (d (rho φ) g, 0) := by
  let Q := (signed sq).range.mkQ
  let I := Q.comp (LinearMap.inl R _ _)
  let O := Q.comp (LinearMap.inr R _ _)
  have hz := (crossed_d (rho φ)).map I
  have hu := (crossed_d (rho ψ)).map O
  have equal : (action hz).comp i = (action hu).comp j := by
    apply MonoidHom.ext
    intro s
    have e : I (d (rho φ) (i s)) = O (d (rho ψ) (j s)) := by
      change Q (d (rho φ) (i s), 0) = Q (0, d (rho ψ) (j s))
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨d (rho (φ.comp i)) s, ?_⟩
      rw [signed_d, Prod.mk_sub_mk, sub_zero, zero_sub]
    have e' : rho φ (i s) = rho ψ (j s) := congrArg (MonoidAlgebra.of ℚ Γ)
      (DFunLike.congr_fun sq s)
    apply Equiv.ext
    intro v
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, eval_action, eval_action, e, e']
  obtain ⟨w, hw, _⟩ := glue _ _ equal
  have fix : action hz g = 1 := by rw [← hw, MonoidHom.comp_apply, hg, map_one]
  have e : I (d (rho φ) g) = 0 := by
    have h := congrArg (fun a : Equiv.Perm (Quot sq) => a 0) fix
    simpa only [eval_action, smul_zero, add_zero, Equiv.Perm.one_apply] using h
  change (signed sq).range.mkQ (d (rho φ) g, 0) = 0 at e
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e
  exact e

end
end Quadrisecants.LiftedSplit
