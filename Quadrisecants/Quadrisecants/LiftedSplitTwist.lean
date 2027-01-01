import Quadrisecants.GridEdge
import Quadrisecants.LiftedSplitCubes

/-!
# Twisted cubical incidence

Choose an edge label from the deck group. Work at the initial vertex
of each cell. A facet on the upper side receives the label of the
edge from the initial vertex to that facet. Square relations at the
three lower faces of a cube imply cancellation on its entire boundary.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Axis Finsupp Chains Rank
noncomputable section

variable {Γ : Type*} [Group Γ] (τ : Edge → Γ)
local notation "Λ" => MonoidAlgebra ℚ Γ

def Flat (p : Cube) : Prop :=
  ∀ a b : Axis, τ (a,p) * τ (b,tip (a,p)) = τ (b,p) * τ (a,tip (b,p))

def weight (a : Axis) (p : Cube) : Λ := MonoidAlgebra.of ℚ Γ (τ (a,p))

theorem weight_unit (a : Axis) (p : Cube) : IsUnit (weight τ a p) :=
  (Group.isUnit (τ (a,p))).map (MonoidAlgebra.of ℚ Γ)

theorem weight_one (a : Axis) (p : Cube) : augmentation (weight τ a p) = 1 := by
  rw [weight, augmentation, MonoidAlgebra.lift_of, MonoidHom.one_apply]

theorem weight_comm {p} (h : Flat τ p) (a b : Axis) :
    weight τ a p * weight τ b (tip (a,p)) = weight τ b p * weight τ a (tip (b,p)) := by
  rw [weight, weight, weight, weight, ← map_mul, ← map_mul, h]

def pair (a : Axis) (p : Cube) : Face →₀ Λ :=
  single (a,p) 1 - single (a,tip (a,p)) (weight τ a p)

def shell (p : Cube) : Face →₀ Λ := pair τ x p + pair τ y p + pair τ z p

def rim (f : Face) : Edge →₀ Λ :=
  let a := f.1
  let p := f.2
  (single (a.prev,p) 1 - single (a.prev,tip (a.next,p)) (weight τ a.next p)) -
    (single (a.next,p) 1 - single (a.next,tip (a.prev,p)) (weight τ a.prev p))

def d : (Face →₀ Λ) →ₗ[Λ] Edge →₀ Λ := linearCombination Λ (rim τ)

theorem d_single (f : Face) (r : Λ) : d τ (single f r) = r • rim τ f :=
  linearCombination_single _ _ _

theorem shell_apply (p : Cube) (a : Axis) (q : Cube) :
    shell τ p (a,q) =
      (if q = p then 1 else 0) - (if below (a,q) = p then weight τ a p else 0) := by
  cases a <;> simp [shell, pair, Finsupp.single_apply, eq_below_iff, eq_comm]

theorem shell_zero {p : Cube} {f : Face} (h : f.2 ≠ p) (k : below f ≠ p) :
    shell τ p f = 0 := by
  obtain ⟨a,q⟩ := f
  rw [shell_apply, ite_eq_right h, ite_eq_right k, sub_zero]

theorem shell_unit (p : Cube) (f : Face) (h : shell τ p f ≠ 0) : IsUnit (shell τ p f) := by
  obtain ⟨a,q⟩ := f
  rw [shell_apply] at h ⊢
  by_cases hp : q = p
  · subst q
    have ne : below (a,p) ≠ p := by
      obtain ⟨i,j,k⟩ := p
      cases a <;> simp [below]
    rw [ite_eq_left rfl, ite_eq_right ne, sub_zero]
    exact isUnit_one
  · rw [ite_eq_right hp, zero_sub] at h ⊢
    split
    · exact (weight_unit τ a p).neg
    · rename_i hn
      rw [ite_eq_right hn, neg_zero] at h
      exact (h rfl).elim

theorem rim_shell (p : Cube) (h : Flat τ p) : d τ (shell τ p) = 0 := by
  simp only [shell, pair, map_add, map_sub, d_single, one_smul, rim, Axis.prev, Axis.next,
    smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [weight_comm τ h x y, weight_comm τ h x z, weight_comm τ h y z,
    tip_comm x y p, tip_comm x z p, tip_comm y z p]
  abel

theorem ordinary_d : ordinary (d τ) = faceBoundaryOver (M := ℚ) ℚ := by
  apply Finsupp.lhom_ext
  rintro ⟨a,p⟩ r
  rw [show single (a,p) r = r • (single (a,p) 1 : Face →₀ ℚ) from by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  congr 1
  rw [ordinary, reduce, linearCombination_single, one_smul, d_single, one_smul,
    faceBoundaryOver_single]
  ext b
  change augmentation (rim τ (a,p) b) = _
  simp only [rim, Finsupp.sub_apply, map_sub, Finsupp.single_apply,
    apply_ite (augmentation (k := ℚ) (P := Γ)), map_one, map_zero, weight_one]

end
end Quadrisecants.LiftedSplit.Grid.Twist
