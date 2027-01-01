import Quadrisecants.AffinePeriod

/-!
# Deck translates of affine lifts

A deck transformation changes the parallel trivializations by fixed
linear maps and the chosen torsor origins by a point-dependent shift.
We construct a comparison separately for each deck transformation.
-/

namespace Quadrisecants.AffinePeriod
open CategoryTheory
noncomputable section

variable {X E M R : Type*} [Groupoid X] [AddCommGroup E] [AddCommGroup M]
  [Semiring R] [Module R E] [Module R M]

/-- The action of a single change of sheets in the chosen coordinates.
The proof only needs its functor on paths, the two linear changes and
the affine comparison on the given torsor. -/
structure Deck (q : E →ₗ[R] M) (D : Transport X M) where
  F : X ⥤ X
  LE : E ≃ₗ[R] E
  LM : M ≃ₗ[R] M
  compat : ∀ v, q (LE v) = LM (q v)
  d : X → M
  comm : ∀ {x y : X} (p : x ⟶ y),
    LM (D.shift p) + d y = d x + D.shift (F.map p)

namespace Deck

variable {q : E →ₗ[R] M} {D : Transport X M} (g : Deck q D)
  {x y : X}

/-- Conjugating a translation uses only the linear change. -/
theorem shift_loop (p : x ⟶ x) : D.shift (g.F.map p) = g.LM (D.shift p) :=
  (add_right_cancel ((g.comm p).trans (add_comm _ _))).symm

/-- Pull back the lift, then undo both coordinate changes. -/
def pull (A : Lift q D) : Lift q D where
  T := {
    shift := fun p => g.LE.symm (A.T.shift (g.F.map p))
    comp := fun p r => by rw [g.F.map_comp, A.T.comp, map_add] }
  offset x := g.LM.symm (A.offset (g.F.obj x) - g.d x)
  comm {x y} p := by
    apply g.LM.injective
    rw [map_add, ← g.compat, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      map_add, LinearEquiv.apply_symm_apply, ← add_sub_assoc, A.comm,
      eq_sub_iff_add_eq'.mpr (g.comm p).symm]
    abel

theorem pull_loop (A : Lift q D) (p : x ⟶ x) :
    (g.pull A).T.shift p = g.LE.symm (A.T.shift (g.F.map p)) := rfl

/-- Equivariant periods suffice for an isomorphism over D. -/
theorem pull_iso {A : Lift q D} (hq : Function.Surjective q)
    (h : ∀ {x : X} (p : x ⟶ x), A.T.shift (g.F.map p) = g.LE (A.T.shift p)) :
    Nonempty (Lift.Iso A (g.pull A)) := by
  apply Lift.iso_of_same hq
  intro x p
  rw [g.pull_loop, h, LinearEquiv.symm_apply_apply]

/-- In the original coordinates a comparison is affine with linear
part LE and covers the prescribed affine action on D. -/
structure Comparison (A : Lift q D) where
  fiber : X → E ≃ E
  affine : ∀ x v w, fiber x (v + w) = fiber x v + g.LE w
  natural : ∀ {x y : X} (p : x ⟶ y) v,
    fiber y (v + A.T.shift p) = fiber x v + A.T.shift (g.F.map p)
  projects : ∀ x v, A.project (g.F.obj x) (fiber x v) = g.LM (A.project x v) + g.d x

def comparison {A : Lift q D} (e : Lift.Iso A (g.pull A)) : g.Comparison A where
  fiber x := (e.fiber x).trans g.LE.toEquiv
  affine x v w := by
    change g.LE (v + w + e.delta x) = g.LE (v + e.delta x) + g.LE w
    rw [add_right_comm, map_add]
  natural p v := by
    change g.LE (e.fiber _ (v + A.T.shift p)) = g.LE (e.fiber _ v) + _
    rw [e.natural, map_add]
    exact congrArg _ (g.LE.apply_symm_apply _)
  projects x v := by
    have h := congrArg g.LM (e.projects x v)
    change g.LM (q (e.fiber x v) + g.LM.symm (A.offset (g.F.obj x) - g.d x)) = _ at h
    rw [map_add, LinearEquiv.apply_symm_apply, ← g.compat, ← add_sub_assoc] at h
    exact sub_eq_iff_eq_add.mp h

theorem comparison_iff (A : Lift q D) (hq : Function.Surjective q) :
    Nonempty (g.Comparison A) ↔
      ∀ {x : X} (p : x ⟶ x), A.T.shift (g.F.map p) = g.LE (A.T.shift p) := by
  constructor
  · rintro ⟨e⟩ x p
    exact add_left_cancel ((e.natural p 0).symm.trans (e.affine x 0 _))
  · intro h
    obtain ⟨e⟩ := g.pull_iso hq h
    exact ⟨g.comparison e⟩

end Deck

end
end Quadrisecants.AffinePeriod
