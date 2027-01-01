import Quadrisecants.AffinePeriodSplit
import Mathlib.Topology.Path

/-!
# Comparing two pullbacks of a period lift

There are two sheets on the source. On their intersection we have one
deck label, constant along paths. Use the corresponding affine comparison
in one direction and its inverse in the other. This yields all the
composition laws without any multiplication law on the comparisons.
-/

namespace Quadrisecants.AffinePeriod
open CategoryTheory Set
noncomputable section

variable {X Z G E M : Type*} [TopologicalSpace X] [Groupoid Z]
  [AddCommGroup E] [Module ℚ E] [AddCommGroup M] [Module ℚ M]
  {q : E →ₗ[ℚ] M} {D : Transport Z M}

/-- Lifted points and paths on each side. Only paths lying on both
sides require a comparison. Their images differ by a deck functor, with
the endpoint equalities inserted to type the two composites. -/
structure Sheets (δ : G → Deck q D) (X : Type*) [TopologicalSpace X] where
  side : Bool → Set X
  point : Bool → X → Z
  move : ∀ s {x y : X} (p : Path x y), (∀ t, p t ∈ side s) → (point s x ⟶ point s y)
  label : X → G
  agree : ∀ {x y : X} (p : Path x y)
      (h : ∀ t, p t ∈ side false) (k : ∀ t, p t ∈ side true),
    ∃ a, label x = a ∧ label y = a ∧
      ∃ (hx : (δ a).F.obj (point false x) = point true x)
        (hy : (δ a).F.obj (point false y) = point true y),
        (δ a).F.map (move false p h) ≫ eqToHom hy = eqToHom hx ≫ move true p k

namespace Sheets

/-- Change from the second indicated side to the first. -/
def swap {V : Type*} (e : V ≃ V) : Bool → Bool → V ≃ V
  | true, false => e
  | false, true => e.symm
  | _, _ => Equiv.refl _

theorem swap_comp {V : Type*} (e : V ≃ V) (s t u : Bool) (v : V) :
    swap e s t (swap e t u v) = swap e s u v := by
  cases s <;> cases t <;> cases u <;> simp [swap]

variable {δ : G → Deck q D} (B : Sheets δ X)
  {A : Lift q D} (C : ∀ a, (δ a).Comparison A)

def linear (s t : Bool) (x : X) : E ≃ E :=
  swap (δ (B.label x)).LE.toEquiv s t

def target (s t : Bool) (x : X) : M ≃ M :=
  let a := δ (B.label x)
  swap (a.LM.toEquiv.trans (Equiv.addRight (a.d (B.point false x)))) s t

def change (s t : Bool) (x : X) : E ≃ E :=
  swap ((C (B.label x)).fiber (B.point false x)) s t

theorem change_comp (s t u : Bool) (x : X) (v : E) :
    B.change C s t x (B.change C t u x v) = B.change C s u x v :=
  swap_comp _ s t u v

theorem change_add (s t : Bool) (x : X) (v w : E) :
    B.change C s t x (v + w) = B.change C s t x v + B.linear s t x w := by
  let a := B.label x
  let z := B.point false x
  cases s <;> cases t
  · rfl
  · change ((C a).fiber z).symm (v + w) =
      ((C a).fiber z).symm v + (δ a).LE.symm w
    apply ((C a).fiber z).injective
    rw [Equiv.apply_symm_apply, (C a).affine, Equiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  · exact (C a).affine z v w
  · rfl

theorem point_eq {x : X} (h : x ∈ B.side false) (k : x ∈ B.side true) :
    (δ (B.label x)).F.obj (B.point false x) = B.point true x := by
  obtain ⟨a, e, _, hx, _, _⟩ := B.agree (Path.refl x) (fun _ => h) (fun _ => k)
  rw [e, hx]

theorem forward_project {x : X} (h : x ∈ B.side false) (k : x ∈ B.side true) (v : E) :
    A.project (B.point true x) (B.change C true false x v) =
      B.target true false x (A.project (B.point false x) v) := by
  rw [← B.point_eq h k]
  exact (C _).projects _ _

theorem change_project (s t : Bool) {x : X} (h : x ∈ B.side s) (k : x ∈ B.side t) (v : E) :
    A.project (B.point s x) (B.change C s t x v) =
      B.target s t x (A.project (B.point t x) v) := by
  cases s <;> cases t
  · rfl
  · apply (B.target true false x).injective
    rw [← B.forward_project C h k, B.change_comp]
    exact (Equiv.apply_symm_apply (B.target true false x) _).symm
  · exact B.forward_project C k h v
  · rfl

theorem forward_natural {x y : X} (p : Path x y)
    (h : ∀ t, p t ∈ B.side false) (k : ∀ t, p t ∈ B.side true) (v : E) :
    B.change C true false y (v + A.T.shift (B.move false p h)) =
      B.change C true false x v + A.T.shift (B.move true p k) := by
  obtain ⟨a, ex, ey, hx, hy, e⟩ := B.agree p h k
  have he := congrArg A.T.shift e
  rw [A.T.comp, A.T.comp, A.T.shift_eqToHom, A.T.shift_eqToHom, add_zero, zero_add] at he
  simp only [change, swap]
  rw [ex, ey, (C a).natural, he]

/-- Transport through a chart intersection commutes with the change
of sheet, including when the two charts use the same sheet. -/
theorem change_natural (s t : Bool) {x y : X} (p : Path x y)
    (h : ∀ u, p u ∈ B.side s) (k : ∀ u, p u ∈ B.side t) (v : E) :
    B.change C s t y (v + A.T.shift (B.move t p k)) =
      B.change C s t x v + A.T.shift (B.move s p h) := by
  cases s <;> cases t
  · rfl
  · apply (B.change C true false y).injective
    rw [B.change_comp, B.forward_natural C p h k, B.change_comp]
    rfl
  · exact B.forward_natural C p k h v
  · rfl

end Sheets
end
end Quadrisecants.AffinePeriod
