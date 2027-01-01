import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.Basic

/-!
# Restriction of a tail character

Representatives of functions modulo constants may have a different
normalization for every group element. Evaluating at two points and
subtracting removes these constants from both laws.
-/

namespace Quadrisecants.TailEvaluation

variable {G H P Q R : Type*} [Monoid G] [Monoid H] [AddCommGroup R]

/-- A difference of evaluations on the larger complement defines a
character as soon as the representatives are additive modulo constants. -/
def differenceCharacter (B : H → Q → R) (q r : Q)
    (hb : ∀ x y, ∃ c, ∀ z, B (x*y) z = B x z + B y z + c) :
    H →* Multiplicative R :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (B x q - B x r)) (by
    intro x y
    obtain ⟨c,h⟩ := hb x y
    change B (x*y) q - B (x*y) r = (B x q - B x r) + (B y q - B y r)
    rw [h q,h r,add_sub_add_right_eq_sub,add_sub_add_comm])

/-- Naturality modulo constants makes the tail period the restriction
of a character along the comparison map. -/
theorem character_of_naturality (φ : G →* H) (l : G → R)
    (A : G → P → R) (B : H → Q → R) (i : Q → P) {q r : P}
    (q' r' : Q) (hq : i q' = q) (hr : i r' = r)
    (hl : ∀ g, l g = A g q - A g r)
    (hb : ∀ x y, ∃ c, ∀ z, B (x*y) z = B x z + B y z + c)
    (hn : ∀ g, ∃ c, ∀ z, A g (i z) = B (φ g) z + c) :
    ∃ χ : H →* Multiplicative R, ∀ g, l g = (χ (φ g)).toAdd := by
  refine ⟨differenceCharacter B q' r' hb,fun g => ?_⟩
  obtain ⟨c,h⟩ := hn g
  change l g = B (φ g) q' - B (φ g) r'
  rw [hl,← hq,← hr,h q',h r',add_sub_add_right_eq_sub]

end Quadrisecants.TailEvaluation
