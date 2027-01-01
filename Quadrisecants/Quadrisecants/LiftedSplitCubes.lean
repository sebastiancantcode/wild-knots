import Quadrisecants.LiftedSplitGrid
import Quadrisecants.LiftedSplitOutside

/-!
# Twisted two-cycles of finite cubical subcomplexes

Ordinary cycles fill in the full grid. Propagate multiplicities along
the complement to restrict these fillings. For twisted coefficients,
use the lower x-face of each cube as a pivot. Its only other possible
incidence is with the adjacent cube in the negative x-direction.
-/

namespace Quadrisecants.LiftedSplit.Grid
open Chains SupportDrop Rank
noncomputable section

variable {A B C Γ : Type*} [Group Γ]
local notation "Λ" => MonoidAlgebra ℚ Γ

/-- Two cubes are adjacent across a face outside the subcomplex. -/
def Step (faces : A ↪ Face) (v w : Cube) : Prop :=
  ∃ f ∉ Set.range faces, (f.2 = v ∧ below f = w) ∨ (f.2 = w ∧ below f = v)

def ConnectedOutside (faces : A ↪ Face) (cubes : C ↪ Cube) : Prop :=
  ∀ v ∉ Set.range cubes, ∀ w ∉ Set.range cubes, Relation.ReflTransGen (Step faces) v w

section Ordinary
variable {M R : Type*} [AddCommGroup M] [Ring R] [Module R M]

theorem step_outside {faces : A ↪ Face} {v w : Cube} (s : Step faces v w) :
    OutsideEdge (boundaryOver (M := M) R) faces (some v) (some w) := by
  obtain ⟨f,hf,e⟩ := s
  apply outside_edge_of_incidence hf
  intro z
  rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem ConnectedOutside.escapes [Finite C] {faces : A ↪ Face} {cubes : C ↪ Cube}
    (conn : ConnectedOutside faces cubes) :
    Escapes (boundaryOver (M := M) R) faces cubes := by
  intro v hv s
  obtain ⟨w,hw⟩ := ((Set.finite_range cubes).union s.finite_toSet).exists_notMem
  refine ⟨some w, fun a ha e => hw (Or.inr (Option.some.inj e ▸ ha)), ?_⟩
  have p := conn v hv w (fun h => hw (Or.inl h))
  clear hw
  induction p with
  | refl => exact .refl
  | tail _ edge ih => exact .tail ih (step_outside edge)

theorem ordinary_exact [Finite C]
    (d : (A →₀ M) →ₗ[R] B →₀ M) (e : (C →₀ M) →ₗ[R] A →₀ M)
    (faces : A ↪ Face) (cubes : C ↪ Cube)
    (cycles : ∀ x, d x = 0 → Closed (Finsupp.mapDomain faces x))
    (inc : ∀ z, boundaryOver R (Finsupp.mapDomain cubes z) = Finsupp.mapDomain faces (e z))
    (conn : ConnectedOutside faces cubes) : d.ker ≤ e.range := by
  intro x hx
  obtain ⟨y,hy⟩ := fill_over R (cycles x (LinearMap.mem_ker.mp hx))
  obtain ⟨z,rfl⟩ := filling_supported conn.escapes x y hy
  exact ⟨z, Finsupp.mapDomain_injective faces.injective ((inc z).symm.trans hy)⟩

end Ordinary

theorem lower_face (v : Cube) :
    boundary (Finsupp.single v 1) (Axis.x,v) = 1 := by
  obtain ⟨i,j,k⟩ := v
  rw [boundary_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne, sub_zero]
  intro h
  have : i-1 = i := congrArg Prod.fst h
  omega

theorem pivots [Finite C]
    (e : (C →₀ Λ) →ₗ[Λ] A →₀ Λ) (faces : A ↪ Face) (cubes : C ↪ Cube)
    (inc : ∀ z, boundary (Finsupp.mapDomain cubes z) = Finsupp.mapDomain faces (ordinary e z))
    (units : ∀ i a, e (Finsupp.single i 1) a ≠ 0 → IsUnit (e (Finsupp.single i 1) a)) :
    ∃ (face : C ↪ A) (r : C → ℕ), (∀ i, faces (face i) = (Axis.x,cubes i)) ∧
      (∀ i, IsUnit (e (Finsupp.single i 1) (face i))) ∧
      ∀ i j, j ≠ i → e (Finsupp.single i 1) (face j) ≠ 0 → r j < r i := by
  have in_faces (i : C) : (Axis.x,cubes i) ∈ Set.range faces := by
    apply Finsupp.mem_range_of_mapDomain_ne_zero
      (x := ordinary e (Finsupp.single i 1))
    rw [← inc, Finsupp.mapDomain_single, lower_face]
    exact one_ne_zero
  choose face hface using in_faces
  have inj : Function.Injective face := by
    intro i j he
    apply cubes.injective
    exact congrArg Prod.snd ((hface i).symm.trans ((congrArg faces he).trans (hface j)))
  have coeff (i j : C) :
      augmentation (e (Finsupp.single i 1) (face j)) =
        boundary (Finsupp.single (cubes i) 1) (Axis.x,cubes j) := by
    have h := DFunLike.congr_fun (inc (Finsupp.single i 1)) (faces (face j))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_apply_of_injective faces.injective,
      hface, ordinary, reduce, Finsupp.linearCombination_single, one_smul,
      Finsupp.mapRange_apply] at h
    exact h.symm
  obtain ⟨m,hm⟩ := (Set.finite_range (fun i => (cubes i).1)).bddAbove
  refine ⟨⟨face, inj⟩, fun i => (m - (cubes i).1).toNat, hface, ?_, ?_⟩
  · intro i
    change IsUnit (e (Finsupp.single i 1) (face i))
    apply units
    intro hz
    have he := coeff i i
    rw [hz, map_zero, lower_face] at he
    exact zero_ne_one he
  · intro i j hji ne
    have hne : augmentation (e (Finsupp.single i 1) (face j)) ≠ 0 :=
      ((units i _ ne).map augmentation).ne_zero
    have diff : cubes j ≠ cubes i := fun h => hji (cubes.injective h)
    rw [coeff, boundary_apply, Finsupp.single_eq_of_ne diff] at hne
    have eq : below (Axis.x,cubes j) = cubes i := by
      by_contra h
      rw [Finsupp.single_eq_of_ne h, sub_zero] at hne
      exact hne rfl
    have h : (cubes j).1 - 1 = (cubes i).1 := congrArg Prod.fst eq
    have hmj : (cubes j).1 ≤ m := hm ⟨j,rfl⟩
    change (m - (cubes j).1).toNat < (m - (cubes i).1).toNat
    omega

/-- No twisted homology or collapse data are needed as assumptions. -/
theorem twisted_exact [Finite C] (hi : LocallyIndicable Γ)
    (d : (A →₀ Λ) →ₗ[Λ] B →₀ Λ) (e : (C →₀ Λ) →ₗ[Λ] A →₀ Λ)
    (faces : A ↪ Face) (cubes : C ↪ Cube)
    (complex : ∀ z, d (e z) = 0)
    (cycles : ∀ x, ordinary d x = 0 → Closed (Finsupp.mapDomain faces x))
    (inc : ∀ z, boundary (Finsupp.mapDomain cubes z) = Finsupp.mapDomain faces (ordinary e z))
    (units : ∀ i a, e (Finsupp.single i 1) a ≠ 0 → IsUnit (e (Finsupp.single i 1) a))
    (conn : ConnectedOutside faces cubes) : d.ker ≤ e.range := by
  obtain ⟨face,r,_,diag,tri⟩ := pivots e faces cubes inc units
  exact collapse hi d e face r diag tri complex (ordinary_exact _ _ faces cubes cycles inc conn)

end
end Quadrisecants.LiftedSplit.Grid
