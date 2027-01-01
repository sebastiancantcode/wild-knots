import Quadrisecants.SeparatorBand
import Quadrisecants.CutLabelsAction

/-! The sum of the coordinates detects the side of the whole band.
Some individual coordinate therefore separates the prescribed points. -/
namespace Quadrisecants.Separator
open Set Filter Finsupp
open scoped Topology
noncomputable section

variable {X I : Type*} [TopologicalSpace X] {A B T : Set X} {W : I → Set X} {p q : X}

theorem ConstantOnPieces.eq {M : Type*} {f : X → M} (h : ConstantOnPieces A f)
    (pc : IsPreconnected T) (s : T ⊆ A) (hp : p ∈ T) (hq : q ∈ T) : f p = f q := by
  have c : IsLocallyConstant (fun x : T => f x.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    exact (continuous_subtype_val.tendsto x).eventually (h x.val (s x.property))
  let _ := isPreconnected_iff_preconnectedSpace.mp pc
  exact c.apply_eq_of_preconnectedSpace ⟨p,hp⟩ ⟨q,hq⟩

def total : (I →₀ ℤ) →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ (fun _ => 1)

theorem total_one (i : I) : total (single i 1) = 1 := by
  rw [total,linearCombination_single,one_smul]

variable [PreconnectedSpace X] (b : Band A B W)
include b

theorem different {a d : X → I →₀ ℤ}
    (ha : ConstantOnPieces A a) (hd : ConstantOnPieces B d)
    (e : ∀ i, ∀ x ∈ W i, a x = single i 1 + d x)
    (hp : p ∈ A) (hq : q ∈ B) : ∃ i, a p i ≠ d q i := by
  classical
  let f (x : X) := if x ∈ A then total (a x) else 1 + total (d x)
  have fa (x) (hx : x ∈ A) : f x = total (a x) := ite_eq_left hx
  have fb (x) (hx : x ∈ B) : f x = 1 + total (d x) := by
    by_cases k : x ∈ A
    · obtain ⟨i,hi⟩ := (b.split x).mp ⟨k,hx⟩
      rw [fa x k,e i x hi,map_add,total_one]
    exact ite_eq_right k
  have c : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    rcases b.cover x with h|h
    · filter_upwards [b.left.mem_nhds h,ha x h] with y hy eq
      rw [fa x h,fa y hy,eq]
    · filter_upwards [b.right.mem_nhds h,hd x h] with y hy eq
      rw [fb x h,fb y hy,eq]
  by_contra! he
  have eq : a p = d q := Finsupp.ext he
  have r := c.apply_eq_of_preconnectedSpace p q
  rw [fa p hp,fb q hq,eq] at r
  omega

end
end Quadrisecants.Separator
