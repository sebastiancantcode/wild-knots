import Quadrisecants.ComplementGroups
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Homology of subcomplexes inside one ambient chain group

Inclusions act on a cycle by keeping its coefficients. The denominator
is pulled back to cycles, so only cycles can represent classes.
-/

namespace Quadrisecants.Mesh
open Set
noncomputable section

structure Model (E M : Type*) [AddCommGroup M] where
  ofData ::
  Z : Set E → AddSubgroup M
  B : Set E → AddSubgroup M
  monoZ : Monotone Z
  monoB : Monotone B

namespace Model
variable {E M : Type*} [AddCommGroup M] (C : Model E M) {U V W : Set E}

def denom (U : Set E) := (C.B U).comap (C.Z U).subtype

abbrev homology (U : Set E) := (C.Z U) ⧸ C.denom U

def push (h : U ⊆ V) : C.homology U →+ C.homology V :=
  QuotientAddGroup.map _ _ (AddSubgroup.inclusion (C.monoZ h))
    (fun _ hx => C.monoB h hx)

def groups : Quadrisecants.Complement.Groups E where
  H := C.homology
  group _ := inferInstance
  map := C.push
  ident U x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rfl
  comp s t x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    rfl

def mk (U : Set E) : C.Z U →+ C.groups.H U := QuotientAddGroup.mk' (C.denom U)

theorem mk_surjective (U : Set E) : Function.Surjective (C.mk U) :=
  QuotientAddGroup.mk_surjective

theorem mk_zero_iff (x : C.Z U) : C.mk U x = 0 ↔ x.val ∈ C.B U :=
  QuotientAddGroup.eq_zero_iff x

theorem mk_eq_iff (x y : C.Z U) : C.mk U x = C.mk U y ↔ x.val - y.val ∈ C.B U := by
  rw [← sub_eq_zero, ← map_sub, C.mk_zero_iff]
  rfl

theorem map_mk (h : U ⊆ V) (x : C.Z U) :
    C.groups.map h (C.mk U x) = C.mk V ⟨x.val,C.monoZ h x.property⟩ := rfl

end Model
end
end Quadrisecants.Mesh
