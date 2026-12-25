module

public import WildKnot.FoxBar
public import WildKnot.MayerBlocks

@[expose] public section

/-!
# Central rotations annihilate twisted bar homology

A central element which fixes the sheets and acts on the coefficient
fiber by a scalar different from one yields an explicit contraction
in degrees zero and one. It is the difference of the two triangles
which interchange the central loop with an arbitrary path.
-/

namespace WildKnot.Fox.System

open Cover

noncomputable section

variable {G : Type} {r : ℕ}

/-- Place one copy of the central loop at every vertex. -/
def insert₀ (r : ℕ) (z : G) : Vec r →ₗ[Coeff] Paths G r :=
  ∑ j : Fin r, (LinearMap.proj j : Vec r →ₗ[Coeff] Coeff).smulRight (path j z)

@[simp] theorem insert₀_vertex (j : Fin r) (z : G) :
    insert₀ r z (vertex j) = path j z := by
  simp [insert₀,vertex,LinearMap.sum_apply,Pi.single_apply]

/-- Sweep the path through the central loop. -/
def insert₁ (r : ℕ) (z : G) : Paths G r →ₗ[Coeff] Faces G r :=
  Finsupp.linearCombination Coeff fun p =>
    Finsupp.single (p.1,p.2,z) 1 - Finsupp.single (p.1,z,p.2) 1

variable [Group G] (D : System G r) (z : G) (central : ∀ g, g * z = z * g)
  (fixed : ∀ j, D.act j z = j) (hχ : D.χ z ≠ 1)

include fixed in
theorem insert₀_eq (x : Vec r) : D.d₁ (insert₀ r z x) = (D.χ z - 1) • x := by
  have he : D.d₁.comp (insert₀ r z) = (D.χ z - 1) • LinearMap.id := by
    apply (Pi.basisFun Coeff (Fin r)).ext
    intro j
    rw [Pi.basisFun_apply]
    change D.d₁ (insert₀ r z (vertex j)) = (D.χ z - 1) • vertex j
    rw [insert₀_vertex,d₁_path,fixed,sub_smul,one_smul]
  exact DFunLike.congr_fun he x

include central fixed in
theorem insert₁_eq (x : Paths G r) :
    D.d₂ (insert₁ r z x) + insert₀ r z (D.d₁ x) = (D.χ z - 1) • x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add,smul_add]
    rw [add_add_add_comm, hx, hy]
  | single p c =>
    obtain ⟨j,g⟩ := p
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul, map_smul,
        ← smul_add, smul_comm (D.χ z - 1)]
    congr 1
    change D.d₂ (insert₁ r z (path j g)) + insert₀ r z (D.d₁ (path j g)) =
      (D.χ z - 1) • path j g
    rw [d₁_path, map_sub, map_smul, insert₀_vertex, insert₀_vertex]
    simp only [insert₁, path, Finsupp.linearCombination_single, one_smul, d₂,
      map_sub, triangle, central g, fixed, sub_smul]
    abel

/-- A chain contraction through degree one in coordinates. -/
structure Contracted (A : MV.Chain) where
  h₀ : A.C₀ →ₗ[Coeff] A.C₁
  h₁ : A.C₁ →ₗ[Coeff] A.C₂
  eq₀ : ∀ x, A.d₁ (h₀ x) = x
  eq₁ : ∀ x, A.d₂ (h₁ x) + h₀ (A.d₁ x) = x

def contract (central : ∀ g, g * z = z * g)
    (fixed : ∀ j, D.act j z = j) (hχ : D.χ z ≠ 1) : Contracted D.bar where
  h₀ := (D.χ z - 1)⁻¹ • insert₀ r z
  h₁ := (D.χ z - 1)⁻¹ • insert₁ r z
  eq₀ x := by
    change D.d₁ ((D.χ z - 1)⁻¹ • insert₀ r z x) = x
    rw [map_smul,D.insert₀_eq z fixed,inv_smul_smul₀ (sub_ne_zero.mpr hχ)]
  eq₁ x := by
    change D.d₂ ((D.χ z - 1)⁻¹ • insert₁ r z x) +
      (D.χ z - 1)⁻¹ • insert₀ r z (D.d₁ x) = x
    rw [map_smul,← smul_add,D.insert₁_eq z central fixed,inv_smul_smul₀ (sub_ne_zero.mpr hχ)]

namespace Contracted

variable {A : MV.Chain} (H : Contracted A)
include H

theorem onto : Function.Surjective A.d₁ := fun x => ⟨_,H.eq₀ x⟩

theorem exact : Function.Exact A.d₂ A.d₁ := by
  intro x
  constructor
  · intro hx
    refine ⟨H.h₁ x, ?_⟩
    simpa only [hx,map_zero,add_zero] using H.eq₁ x
  · rintro ⟨y,rfl⟩
    exact A.sq y

theorem acyclic : Subsingleton A.H₁ := A.vanishing.mpr H.exact

def zero (A B : MV.Chain) : MV.Map A B where
  f₂ := 0
  f₁ := 0
  f₀ := 0
  comm₂ _ := map_zero _
  comm₁ _ := map_zero _

/-- A contraction in degrees 0 and 1 suffices for the cut interface. -/
def torusModel (n : ℕ) : MV.TorusModel n A where
  project := zero _ _
  lift := zero _ _
  retracts := {
    h₀ := H.h₀
    h₁ := H.h₁
    eq₀ := fun x => by simpa [zero] using (H.eq₀ x).symm
    eq₁ := fun x => by simpa [zero] using (H.eq₁ x).symm }

end Contracted
end
end WildKnot.Fox.System
