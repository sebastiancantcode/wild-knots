import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Chains on sufficiently fine grids

Use germs of sequences under refinement. A representative becomes a
sequence of successive subdivisions from some level on. All equations
of chains are witnessed on one common refinement.
-/

namespace Quadrisecants.Mesh
open Filter Set
noncomputable section

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]
abbrev Limit (M : Type*) := Germ (atTop : Filter ℕ) M

def lift (d : M →+ N) : Limit M →+ Limit N where
  toFun := Germ.map d
  map_zero' := by
    change (Germ.ofFun (fun _ : ℕ => d 0) : Limit N) = Germ.ofFun (fun _ => 0)
    simp
  map_add' a b := by
    induction a, b using Germ.inductionOn₂ with
    | _ f g =>
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun i => map_add d (f i) (g i)

theorem lift_apply (d : M →+ N) (f : ℕ → M) :
    lift d (Germ.ofFun f) = Germ.ofFun (fun i => d (f i)) := rfl

def chains (r : M →+ M) (B : ℕ → AddSubgroup M) : AddSubgroup (Limit M) where
  carrier := {g | ∃ f : ℕ → M, Germ.ofFun f = g ∧ ∀ᶠ n in atTop, f (n+1) = r (f n) ∧ f n ∈ B n}
  zero_mem' := ⟨0,rfl,Eventually.of_forall fun n => ⟨(map_zero r).symm,(B n).zero_mem⟩⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl,hf⟩ ⟨g,rfl,hg⟩
    refine ⟨f+g,rfl,?_⟩
    filter_upwards [hf,hg] with n h k
    exact ⟨(congrArg₂ (· + ·) h.1 k.1).trans (map_add r _ _).symm,(B n).add_mem h.2 k.2⟩
  neg_mem' := by
    rintro _ ⟨f,rfl,hf⟩
    refine ⟨-f,rfl,?_⟩
    filter_upwards [hf] with n h
    exact ⟨(congrArg Neg.neg h.1).trans (map_neg r _).symm,(B n).neg_mem h.2⟩

theorem chains_map {r : M →+ M} {s : N →+ N} {B : ℕ → AddSubgroup M}
    {C : ℕ → AddSubgroup N} (d : M →+ N)
    (comm : ∀ x, d (r x) = s (d x)) (sub : ∀ i x, x ∈ B i → d x ∈ C i)
    {x : Limit M} (h : x ∈ chains r B) : lift d x ∈ chains s C := by
  obtain ⟨f,rfl,hf⟩ := h
  refine ⟨fun i => d (f i),rfl,?_⟩
  filter_upwards [hf] with i h
  exact ⟨(congrArg d h.1).trans (comm _),sub i _ h.2⟩

end
end Quadrisecants.Mesh
