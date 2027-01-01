import Quadrisecants.GridSpace
import Mathlib.Topology.LocallyConstant.Basic

/-! Realize any locally constant function on a compact set by assigning
a value to each incident cube of a fine grid, and zero elsewhere. -/
namespace Quadrisecants.LiftedSplit.Grid
open Set
noncomputable section

variable {M : Type*} {K : Set Space}

theorem cells_constant (hk : IsCompact K) {f : K → M} (hf : IsLocallyConstant f) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Cube, ∀ x y : K,
      x.val ∈ cell n p → y.val ∈ cell n p → f x = f y := by
  have chart (x : K) :
      ∃ U : Set Space, IsOpen U ∧ (Subtype.val : K → Space) ⁻¹' U = f ⁻¹' {f x} :=
    isOpen_induced_iff.mp (hf {f x})
  choose U op eq using chart
  have cov : K ⊆ ⋃ i, U i := by
    intro x hx
    let a : K := ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨a,(eq a).symm.subset (show a ∈ f ⁻¹' {f a} from rfl)⟩
  obtain ⟨N,hN⟩ := cells_subordinate hk op cov
  refine ⟨N,?_⟩
  intro n hn p x y hx hy
  obtain ⟨i,hi⟩ := hN n hn p ⟨x,hx,x.property⟩
  have c (a : K) (ha : a.val ∈ cell n p) : f a = f i :=
    (eq i).subset (show a ∈ Subtype.val ⁻¹' U i from hi ha)
  exact (c x hx).trans (c y hy).symm

variable [Zero M]

def Represents (n : ℕ) (v : Cube →₀ M) (f : K → M) : Prop :=
  ∀ (x : K) (p : Cube), x.val ∈ cell n p → v p = f x

theorem represent_cubes (hk : IsCompact K) {f : K → M} (hf : IsLocallyConstant f) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : Cube →₀ M,
      Represents n v f ∧ ∀ p, v p ≠ 0 → (cell n p ∩ K).Nonempty := by
  classical
  obtain ⟨N,hN⟩ := cells_constant hk hf
  refine ⟨N,fun n hn => ?_⟩
  let pick (p : Cube) (h : (cell n p ∩ K).Nonempty) : K :=
    ⟨h.choose,h.choose_spec.2⟩
  let w (p : Cube) := if h : (cell n p ∩ K).Nonempty then f (pick p h) else 0
  have hit (p : Cube) (h : w p ≠ 0) : (cell n p ∩ K).Nonempty := by
    by_contra hp
    exact h (dite_eq_right hp)
  let v := Finsupp.ofSupportFinite w ((cells_finite hk n).subset (fun p => hit p))
  refine ⟨v,?_,hit⟩
  intro x p hx
  have hp : (cell n p ∩ K).Nonempty := ⟨x,hx,x.property⟩
  change w p = f x
  rw [show w p = f (pick p hp) from dite_eq_left hp]
  exact hN n hn p _ _ hp.choose_spec.1 hx

end
end Quadrisecants.LiftedSplit.Grid
