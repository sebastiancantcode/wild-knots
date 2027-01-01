import Quadrisecants.Projective
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Lifting the overlap cocycle

A crossed map gives a homomorphism into the semidirect product of its
coefficient module by the domain group. Lift this homomorphism on a
free basis. Both coordinates of the projected lift are forced by the
universal property of the free group.
-/

namespace Quadrisecants.LiftedSplit
open Projective
noncomputable section

variable {S R E M : Type*} [Group S] [Ring R] [AddCommGroup E] [Module R E]
  [AddCommGroup M] [Module R M]

structure Extension (ρ : S →* R) (M : Type*) where
  group : S
  shift : M

namespace Extension
variable {ρ : S →* R}

omit [AddCommGroup M] [Module R M] in
@[ext] theorem ext {a b : Extension ρ M} (h : a.group = b.group) (e : a.shift = b.shift) :
    a = b := by
  cases a
  cases b
  congr

instance : Group (Extension ρ M) where
  one := ⟨1, 0⟩
  mul a b := ⟨a.group * b.group, a.shift + ρ a.group • b.shift⟩
  inv a := ⟨a.group⁻¹, -(ρ a.group⁻¹ • a.shift)⟩
  one_mul a := ext (one_mul _) (by
    change 0 + ρ 1 • a.shift = a.shift
    rw [map_one, one_smul, zero_add])
  mul_one a := ext (mul_one _) (by
    change a.shift + ρ a.group • (0 : M) = a.shift
    rw [smul_zero, add_zero])
  mul_assoc a b c := ext (mul_assoc _ _ _) (by
    change a.shift + ρ a.group • b.shift + ρ (a.group * b.group) • c.shift =
      a.shift + ρ a.group • (b.shift + ρ b.group • c.shift)
    rw [map_mul, smul_add, mul_smul, add_assoc])
  inv_mul_cancel a := ext (inv_mul_cancel _) (neg_add_cancel _)

def graph {f : S → M} (hf : Crossed ρ f) : S →* Extension ρ M where
  toFun s := ⟨s, f s⟩
  map_one' := by
    have h := hf 1 1
    rw [one_mul, map_one, one_smul] at h
    exact ext rfl (add_left_cancel (h.symm.trans (add_zero _).symm))
  map_mul' s t := ext rfl (hf s t)

def project (ρ : S →* R) (q : E →ₗ[R] M) : Extension ρ E →* Extension ρ M where
  toFun a := ⟨a.group, q a.shift⟩
  map_one' := ext rfl (map_zero q)
  map_mul' a b := ext rfl (by
    change q (a.shift + ρ a.group • b.shift) = q a.shift + ρ a.group • q b.shift
    rw [map_add, map_smul])

end Extension

theorem free_lift {T : Type*} (B : S ≃* FreeGroup T)
    {ρ : S →* R} {f : S → M} (hf : Crossed ρ f)
    (q : E →ₗ[R] M) (hq : Function.Surjective q) :
    ∃ z : S → E, Crossed ρ z ∧ ∀ s, q (z s) = f s := by
  choose e he using fun s => hq (f s)
  let u : FreeGroup T →* Extension ρ E :=
    FreeGroup.lift (fun a => ⟨B.symm (FreeGroup.of a), e (B.symm (FreeGroup.of a))⟩)
  have eq₀ : (Extension.project ρ q).comp u = (Extension.graph hf).comp B.symm.toMonoidHom := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply]
    unfold u
    rw [FreeGroup.lift_apply_of]
    exact Extension.ext rfl (he _)
  let w := u.comp B.toMonoidHom
  have eq : (Extension.project ρ q).comp w = Extension.graph hf := by
    apply MonoidHom.ext
    intro s
    exact (DFunLike.congr_fun eq₀ (B s)).trans
      (congrArg (Extension.graph hf) (B.symm_apply_apply s))
  have group (s) : (w s).group = s := congrArg Extension.group (DFunLike.congr_fun eq s)
  refine ⟨fun s => (w s).shift, ?_, fun s =>
    congrArg Extension.shift (DFunLike.congr_fun eq s)⟩
  intro s t
  dsimp only
  rw [map_mul]
  change (w s).shift + ρ (w s).group • (w t).shift = _
  rw [group]

end
end Quadrisecants.LiftedSplit
