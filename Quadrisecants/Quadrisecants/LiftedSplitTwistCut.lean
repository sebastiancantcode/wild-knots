import Quadrisecants.LiftedSplitTwist
import Quadrisecants.LiftedSplitCaps
import Quadrisecants.LiftedSplitDegree

/-!
# Restricting the twisted incidence formulas to a cubical region

The target of the face boundary is the free module on all grid edges.
This allows direct use of path chains without reindexing the edges.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Finsupp Chains Rank
noncomputable section

variable {Γ : Type*} [Group Γ] (τ : Edge → Γ) (K : Region)
local notation "Λ" => MonoidAlgebra ℚ Γ

def faces : K.faces ↪ Face := ⟨Subtype.val, Subtype.val_injective⟩
def cubes : K.cubes ↪ Cube := ⟨Subtype.val, Subtype.val_injective⟩

def faceMap : (K.faces →₀ Λ) →ₗ[Λ] Edge →₀ Λ :=
  (d τ).comp (lmapDomain Λ Λ (faces K))

def cubeMap : (K.cubes →₀ Λ) →ₗ[Λ] K.faces →₀ Λ :=
  linearCombination Λ fun c => comapDomain (faces K) (shell τ c.val) (faces K).injective.injOn

theorem faceMap_single (f : K.faces) :
    faceMap τ K (single f 1) = rim τ f.val := by
  rw [faceMap, LinearMap.comp_apply, lmapDomain_apply, mapDomain_single, d_single, one_smul]
  rfl

theorem cubeMap_single (c : K.cubes) (f : K.faces) :
    cubeMap τ K (single c 1) f = shell τ c.val f.val := by
  rw [cubeMap, linearCombination_single, one_smul]
  rfl

theorem extends_shell (c : K.cubes) :
    mapDomain (faces K) (cubeMap τ K (single c 1)) = shell τ c.val := by
  rw [cubeMap, linearCombination_single, one_smul]
  apply mapDomain_comapDomain _ (faces K).injective
  intro f hf
  have h : f.2 = c.val ∨ below f = c.val := by
    by_contra! hn
    exact mem_support_iff.mp hf (shell_zero τ hn.1 hn.2)
  have mem : f ∈ K.faces := by
    apply K.sides f
    rcases h with h|h
    · exact Or.inl (h.symm ▸ c.property)
    · exact Or.inr (h.symm ▸ c.property)
  exact ⟨⟨f,mem⟩,rfl⟩

theorem complex (flat : ∀ p ∈ K.cubes, Flat τ p) (v) :
    faceMap τ K (cubeMap τ K v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,add_zero]
  | single c a =>
    rw [show single c a = a • (single c 1 : K.cubes →₀ Λ) from by
      rw [smul_single, smul_eq_mul, mul_one], map_smul, map_smul, faceMap,
      LinearMap.comp_apply, lmapDomain_apply, extends_shell, rim_shell τ _ (flat _ c.property),
      smul_zero]

theorem reduce_domain {I J : Type*} (ι : I → J) :
    ordinary (lmapDomain Λ Λ ι) = lmapDomain ℚ ℚ ι := by
  apply Finsupp.lhom_ext
  intro i a
  rw [ordinary, reduce, linearCombination_single, lmapDomain_apply, mapDomain_single,
    mapRange_single, map_one, smul_single, smul_eq_mul, mul_one, lmapDomain_apply,
    mapDomain_single]

theorem cycles (x : K.faces →₀ ℚ) (hx : ordinary (faceMap τ K) x = 0) :
    Closed (mapDomain (faces K) x) := by
  have e : ordinary (faceMap τ K) =
      (ordinary (d τ)).comp (ordinary (lmapDomain Λ Λ (faces K))) :=
    reduce_comp _ _ _
  rw [e, ordinary_d, reduce_domain, LinearMap.comp_apply, lmapDomain_apply] at hx
  exact (faceBoundaryOver_eq_zero_iff ℚ _).mp hx

theorem aug_shell (c : Cube) (a : Axis) (p : Cube) :
    augmentation (shell τ c (a,p)) = boundary (single c 1) (a,p) := by
  rw [shell_apply, boundary_apply]
  simp only [Finsupp.single_apply, map_sub, apply_ite (augmentation (k := ℚ) (P := Γ)),
    map_one, map_zero, weight_one, eq_comm]

theorem incidence (z : K.cubes →₀ ℚ) :
    boundary (mapDomain (cubes K) z) = mapDomain (faces K) (ordinary (cubeMap τ K) z) := by
  let e := (lmapDomain Λ Λ (faces K)).comp (cubeMap τ K)
  have h : ordinary e =
      (ordinary (lmapDomain Λ Λ (faces K))).comp (ordinary (cubeMap τ K)) :=
    reduce_comp _ _ _
  rw [reduce_domain] at h
  change boundary (lmapDomain ℚ ℚ (cubes K) z) = ((lmapDomain ℚ ℚ (faces K)).comp
    (ordinary (cubeMap τ K))) z
  rw [← h]
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | single c a =>
    rw [show single c a = a • (single c 1 : K.cubes →₀ ℚ) from by
      rw [smul_single, smul_eq_mul, mul_one], map_smul, map_smul, map_smul,
      lmapDomain_apply, mapDomain_single, ordinary, reduce, linearCombination_single, one_smul]
    congr 1
    unfold e
    rw [LinearMap.comp_apply, lmapDomain_apply, extends_shell]
    apply Finsupp.ext
    rintro ⟨b,p⟩
    exact (aug_shell τ c.val b p).symm

/-- A cube on a side of the cut has all six faces on that side. -/
def OnSide (c : K.cubes) (U : Set K.faces) : Prop :=
  ∀ f : K.faces, f.val.2 = c.val ∨ below f.val = c.val → f ∈ U

theorem supported (c : K.cubes) {U : Set K.faces} (h : OnSide K c U) :
    cubeMap τ K (single c 1) ∈ Finsupp.supported Λ Λ U := by
  apply (mem_supported Λ _).mpr
  intro f hf
  apply h f
  by_contra! hn
  apply mem_support_iff.mp hf
  rw [cubeMap_single, shell_zero τ hn.1 hn.2]

variable {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℚ Γ) M]

/-- Incidence, cancellation, the untwisted comparison and pivot units
all follow from the edge labeling and the region. -/
def cut [Finite K.cubes] (flat : ∀ c ∈ K.cubes, Flat τ c)
    (conn : ConnectedOutside (faces K) (cubes K))
    (I O : Set K.faces) (split : ∀ c, OnSide K c I ∨ OnSide K c O)
    (q : (Edge →₀ Λ) →ₗ[Λ] M) (shared : ∀ f ∈ I ∩ O, q (rim τ f.val) = 0) :
    CubicalCut Γ M where
  A := K.faces
  B := Edge
  C := K.cubes
  finite := inferInstance
  faces := faces K
  cubes := cubes K
  d := faceMap τ K
  e := cubeMap τ K
  complex := complex τ K flat
  cycles := cycles τ K
  inc := incidence τ K
  units c f := by rw [cubeMap_single]; exact shell_unit τ _ _
  conn := conn
  inside := I
  outside := O
  sides c := (split c).imp (supported τ K c) (supported τ K c)
  q := q
  shared f hf := by rw [faceMap_single]; exact shared f hf

end
end Quadrisecants.LiftedSplit.Grid.Twist
