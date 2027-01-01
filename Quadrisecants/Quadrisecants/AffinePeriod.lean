import Quadrisecants.PeriodLift
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Tactic.Abel

/-!
# Affine transports on a full preimage

Use the path groupoid in a parallel trivialization of the coefficients.
Only the translations remain. A period is defined on loops alone, and its
cyclicity expresses invariance under change of basepoint. The groupoid may
have any number of components, including zero.
-/

namespace Quadrisecants.AffinePeriod
open CategoryTheory
noncomputable section

variable {X E M R : Type*} [Groupoid X] [AddCommGroup E] [AddCommGroup M]

/-- Shifts of parallel transport, in coordinates with one origin per fiber. -/
structure Transport (X E : Type*) [Groupoid X] [AddCommGroup E] where
  shift : ∀ {x y : X}, (x ⟶ y) → E
  comp : ∀ {x y z : X} (p : x ⟶ y) (r : y ⟶ z), shift (p ≫ r) = shift p + shift r

/-- An additive assignment on loops, independent of where a loop is cut. -/
structure Period (X E : Type*) [Groupoid X] [AddCommGroup E] where
  loop : ∀ {x : X}, (x ⟶ x) → E
  add : ∀ {x : X} (p r : x ⟶ x), loop (p ≫ r) = loop p + loop r
  cyclic : ∀ {x y : X} (p : x ⟶ y) (r : y ⟶ x), loop (p ≫ r) = loop (r ≫ p)

variable {x y z : X}

def Transport.period (T : Transport X E) : Period X E where
  loop := T.shift
  add := T.comp
  cyclic p r := by rw [T.comp, T.comp, add_comm]

@[simp] theorem Transport.shift_id (T : Transport X E) (x : X) : T.shift (𝟙 x) = 0 := by
  have h := T.comp (𝟙 x) (𝟙 x)
  rw [Category.id_comp] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

@[simp] theorem Transport.shift_inv (T : Transport X E) (p : x ⟶ y) :
    T.shift (inv p) = -T.shift p := by
  apply eq_neg_of_add_eq_zero_left
  rw [← T.comp, IsIso.inv_hom_id, T.shift_id]

@[simp] theorem Transport.shift_eqToHom (T : Transport X E) (h : x = y) :
    T.shift (eqToHom h) = 0 := by
  subst y
  exact T.shift_id _

/-- One chosen object for each component of the groupoid. -/
def base (x : X) := (Quotient.mk (isIsomorphicSetoid X) x).out

theorem base_eq (p : x ⟶ y) : base x = base y :=
  congrArg Quotient.out (Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨p⟩))

open Classical in
def spoke (x : X) : base x ⟶ x :=
  if h : base x = x then eqToHom h
  else Classical.choice (Groupoid.isIsomorphic_iff_nonempty_hom.mp
    (@Quotient.mk_out' X (isIsomorphicSetoid X) x))

theorem base_base (x : X) : base (base x) = base x := base_eq (spoke x)

theorem Transport.shift_spoke_base (T : Transport X E) (x : X) :
    T.shift (spoke (base x)) = 0 := by
  rw [spoke, dite_eq_left (base_base x), T.shift_eqToHom]

/-- A return path through the common basepoint. It depends only on the ends. -/
def back (p : x ⟶ y) : y ⟶ x :=
  inv (spoke y) ≫ eqToHom (base_eq p).symm ≫ spoke x

theorem back_loop (p : x ⟶ x) : back p = 𝟙 x := by simp [back]

theorem back_comp (p : x ⟶ y) (r : y ⟶ z) : back (p ≫ r) = back r ≫ back p := by
  simp [back]

/-- Extend the period from loops to all arrows by closing through the
basepoint. Cyclicity moves the cut to the middle object for composition. -/
def Period.extend (β : Period X E) : Transport X E where
  shift p := β.loop (p ≫ back p)
  comp p r := by
    rw [back_comp, ← Category.assoc (p ≫ r), β.cyclic _ (back p),
      Category.assoc p, ← Category.assoc (back p), β.add, β.cyclic (back p)]

theorem Period.extend_loop (β : Period X E) (p : x ⟶ x) :
    β.extend.shift p = β.loop p := by simp [extend, back_loop]

theorem Transport.close (T : Transport X E) (p : x ⟶ y) :
    T.shift (p ≫ back p) + T.shift (spoke y) = T.shift (spoke x) + T.shift p := by
  simp only [back, T.comp, T.shift_inv, T.shift_eqToHom]
  abel

variable [Semiring R] [Module R E] [Module R M]

/-- In these coordinates the fiber map is `v ↦ q v + offset x`. -/
structure Lift (q : E →ₗ[R] M) (D : Transport X M) where
  T : Transport X E
  offset : X → M
  comm : ∀ {x y : X} (p : x ⟶ y), q (T.shift p) + offset y = offset x + D.shift p

variable {q : E →ₗ[R] M} {D : Transport X M}

def Lift.project (A : Lift q D) (x : X) (v : E) := q v + A.offset x

theorem Lift.natural (A : Lift q D) (p : x ⟶ y) (v : E) :
    A.project y (v + A.T.shift p) = A.project x v + D.shift p := by
  unfold project
  rw [map_add, add_assoc, A.comm, add_assoc]

theorem Lift.projects_loop (A : Lift q D) (p : x ⟶ x) :
    q (A.T.shift p) = D.shift p := by
  have h := A.comm p
  rw [add_comm (A.offset x)] at h
  exact add_right_cancel h

/-- Prescribe the image of zero over each basepoint, and extend the
affine map by transport. Surjectivity of q is unnecessary here. -/
def Period.lift (β : Period X E)
    (h : ∀ {x : X} (p : x ⟶ x), q (β.loop p) = D.shift p)
    (origin : X → M) : Lift q D where
  T := β.extend
  offset x := origin (base x) + D.shift (spoke x)
  comm {x y} p := by
    change q (β.loop (p ≫ back p)) + _ = _
    rw [h, congrArg origin (base_eq p), add_left_comm, D.close p, add_assoc]

theorem Period.lift_loop (β : Period X E)
    (h : ∀ {x : X} (p : x ⟶ x), q (β.loop p) = D.shift p)
    (origin : X → M) (p : x ⟶ x) :
    (β.lift h origin).T.shift p = β.loop p := β.extend_loop p

theorem Period.lift_origin (β : Period X E)
    (h : ∀ {x : X} (p : x ⟶ x), q (β.loop p) = D.shift p)
    (origin : X → M) (x : X) :
    (β.lift h origin).project (base x) 0 = origin (base x) := by
  simp only [Lift.project, lift, map_zero, zero_add, D.shift_spoke_base, add_zero, base_base]

namespace Lift

/-- A translation in each fiber respecting both transport and projection. -/
structure Iso (A B : Lift q D) where
  delta : X → E
  comm : ∀ {x y : X} (p : x ⟶ y), A.T.shift p + delta y = delta x + B.T.shift p
  over : ∀ x, q (delta x) + B.offset x = A.offset x

variable {A B : Lift q D}

def Iso.fiber (e : Iso A B) (x : X) : E ≃ E := Equiv.addRight (e.delta x)

theorem Iso.natural (e : Iso A B) (p : x ⟶ y) (v : E) :
    e.fiber y (v + A.T.shift p) = e.fiber x v + B.T.shift p := by
  change v + A.T.shift p + e.delta y = v + e.delta x + B.T.shift p
  rw [add_assoc, e.comm, add_assoc]

theorem Iso.projects (e : Iso A B) (x : X) (v : E) :
    B.project x (e.fiber x v) = A.project x v := by
  change q (v + e.delta x) + B.offset x = q v + A.offset x
  rw [map_add, add_assoc, e.over]

/-- Match zero in the first lift to a specified point of the second over
the same origin at each basepoint. Extend these matches by transport. -/
def compare (same : ∀ {x : X} (p : x ⟶ x), A.T.shift p = B.T.shift p)
    (t : X → E) (matchBase : ∀ x, q (t (base x)) + B.offset (base x) = A.offset (base x)) :
    Iso A B where
  delta x := t (base x) + B.T.shift (spoke x) - A.T.shift (spoke x)
  comm {x y} p := by
    have step (T : Transport X E) :
        T.shift p = T.shift (p ≫ back p) + T.shift (spoke y) - T.shift (spoke x) :=
      eq_sub_iff_add_eq'.mpr (T.close p).symm
    rw [step A.T, step B.T, same, congrArg t (base_eq p)]
    abel
  over x := by
    rw [map_sub, map_add, sub_add_eq_add_sub, add_assoc, B.comm, ← add_assoc, matchBase,
      ← A.comm, add_sub_cancel_left]

theorem compare_base (same : ∀ {x : X} (p : x ⟶ x), A.T.shift p = B.T.shift p)
    (t : X → E) (matchBase : ∀ x, q (t (base x)) + B.offset (base x) = A.offset (base x))
    (x : X) : (compare same t matchBase).fiber (base x) 0 = t (base x) := by
  change 0 + (t (base (base x)) + B.T.shift (spoke (base x)) -
    A.T.shift (spoke (base x))) = t (base x)
  rw [B.T.shift_spoke_base, A.T.shift_spoke_base, base_base, zero_add, add_zero, sub_zero]

theorem Iso.unique (e f : Iso A B) (h : ∀ x, e.delta (base x) = f.delta (base x)) : e = f := by
  have eq : e.delta = f.delta := by
    funext x
    apply add_left_cancel (a := A.T.shift (spoke x))
    rw [e.comm, f.comm, h]
  cases e
  cases f
  congr

/-- Equality of periods is sufficient for an isomorphism over D when
the coefficient map is onto. -/
theorem iso_of_same (hq : Function.Surjective q)
    (same : ∀ {x : X} (p : x ⟶ x), A.T.shift p = B.T.shift p) : Nonempty (Iso A B) := by
  choose t ht using fun x => hq (A.offset x - B.offset x)
  exact ⟨compare same t fun x => eq_sub_iff_add_eq.mp (ht (base x))⟩

theorem iso_iff (hq : Function.Surjective q) :
    Nonempty (Iso A B) ↔ ∀ {x : X} (p : x ⟶ x), A.T.shift p = B.T.shift p := by
  refine ⟨?_, iso_of_same hq⟩
  rintro ⟨e⟩ x p
  exact add_right_cancel ((e.comm p).trans (add_comm _ _))

end Lift

end
end Quadrisecants.AffinePeriod
