import Quadrisecants.CutLabels
import Mathlib.GroupTheory.Perm.Basic

/-!
# Descending a displacement across a cut

Use only the mapping property of the pushout for the permutation
group of the enlarged free module. Neither boundary map has to be
injective. The two homomorphisms agree on the cut because its
translation was deleted.
-/

namespace Quadrisecants.CutLabels
open Projective
noncomputable section

variable {G H R M : Type*} [Group G] [Group H] [Ring R] [AddCommGroup M] [Module R M]
  {r : G →* R} {c : G → M}

private theorem at_one (hc : Crossed r c) : c 1 = 0 := by
  have h := hc 1 1
  rw [one_mul, map_one, one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

def action (hc : Crossed r c) : G →* Equiv.Perm M where
  toFun g :=
    { toFun := fun v => c g + r g • v
      invFun := fun v => c g⁻¹ + r g⁻¹ • v
      left_inv := by
        intro v
        simp only [smul_add, ← add_assoc, ← hc _ _, ← mul_smul, ← map_mul, inv_mul_cancel,
          at_one hc, map_one, one_smul, zero_add]
      right_inv := by
        intro v
        simp only [smul_add, ← add_assoc, ← hc _ _, ← mul_smul, ← map_mul, mul_inv_cancel,
          at_one hc, map_one, one_smul, zero_add] }
  map_one' := by
    ext v
    change c 1 + r 1 • v = v
    rw [at_one hc, map_one, one_smul, zero_add]
  map_mul' g h := by
    ext v
    change c (g*h) + r (g*h) • v = c g + r g • (c h + r h • v)
    rw [hc, map_mul, smul_add, mul_smul, add_assoc]

theorem eval_action (hc : Crossed r c) (g : G) (v : M) :
    action hc g v = c g + r g • v := rfl

variable {S O : Type*} [Group S] [Group O]
  (φ : G →* H) (ψ : O →* H) (i : S →* G) (j : S →* O)

/-- The part of van Kampen needed for this coefficient module. -/
def Glues (M : Type*) : Prop :=
  ∀ (u : G →* Equiv.Perm M) (v : O →* Equiv.Perm M),
    u.comp i = v.comp j → ∃ w : H →* Equiv.Perm M, w.comp φ = u ∧ w.comp ψ = v

theorem constant_on_fibers (agree : φ.comp i = ψ.comp j) (glue : Glues φ ψ i j M)
    (t : H →* R) {z : G → M} (hz : Crossed (t.comp φ) z)
    (zero : ∀ s, z (i s) = 0)
    {a b : G} (he : φ a = φ b) : z a = z b := by
  have empty : Crossed (t.comp ψ) (fun _ => (0 : M)) := by
    intro x y
    rw [smul_zero,zero_add]
  have equal : (action hz).comp i = (action empty).comp j := by
    apply MonoidHom.ext
    intro s
    apply Equiv.ext
    intro v
    have e : φ (i s) = ψ (j s) := DFunLike.congr_fun agree s
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,eval_action,eval_action,
      MonoidHom.comp_apply,MonoidHom.comp_apply,zero,e]
  obtain ⟨w,hw,_⟩ := glue _ _ equal
  have e : action hz a = action hz b := by
    rw [← hw,MonoidHom.comp_apply,MonoidHom.comp_apply,he]
  have out := congrArg (fun f : Equiv.Perm M => f 0) e
  simpa only [eval_action,smul_zero,add_zero] using out

end
end Quadrisecants.CutLabels
