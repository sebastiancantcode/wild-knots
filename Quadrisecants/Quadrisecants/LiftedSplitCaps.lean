import Quadrisecants.LiftedSplitCubes
import Quadrisecants.LiftedSplit

/-!
# Cubical caps for a class on the overlap

The two caps have cancelling boundaries. Fill their sum in a suitable
finite subdomain. Each cube of the filling lies on one side. The two
portions of the filling give a chain on the shared faces with the same
boundary as the first cap. Its class is zero by the face relations.
The finite subdomain may depend on the class being tested.
-/

namespace Quadrisecants.LiftedSplit
open SupportDrop Chains Quadrisecants.LiftedSplit.Grid
noncomputable section

section ChainArgument
variable {A B C M R : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (d : (A →₀ R) →ₗ[R] B →₀ R) (e : (C →₀ R) →ₗ[R] A →₀ R)
  (I O : Set A)

theorem separate (complex : ∀ z, d (e z) = 0)
    (sides : ∀ c, e (Finsupp.single c 1) ∈ Finsupp.supported R R I ∨
                    e (Finsupp.single c 1) ∈ Finsupp.supported R R O)
    (z : C →₀ R) :
    e z ∈ (Finsupp.supported R R I ⊓ d.ker) ⊔ (Finsupp.supported R R O ⊓ d.ker) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | single c a =>
    rw [show Finsupp.single c a = a • (Finsupp.single c 1 : C →₀ R) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul]
    apply Submodule.smul_mem
    have hz := LinearMap.mem_ker.mpr (complex (Finsupp.single c 1))
    rcases sides c with h|h
    · exact Submodule.mem_sup_left ⟨h,hz⟩
    · exact Submodule.mem_sup_right ⟨h,hz⟩

/-- The two sets of faces may intersect. Only the boundaries of
individual shared faces have to be killed by the class map. -/
theorem caps_vanish (complex : ∀ z, d (e z) = 0) (exact₂ : d.ker ≤ e.range)
    (sides : ∀ c, e (Finsupp.single c 1) ∈ Finsupp.supported R R I ∨
                    e (Finsupp.single c 1) ∈ Finsupp.supported R R O)
    (q : (B →₀ R) →ₗ[R] M)
    (shared : ∀ a ∈ I ∩ O, q (d (Finsupp.single a 1)) = 0)
    (u v : A →₀ R) (hu : u ∈ Finsupp.supported R R I) (hv : v ∈ Finsupp.supported R R O)
    (cancel : d u + d v = 0) : q (d u) = 0 := by
  obtain ⟨z,hz⟩ := exact₂ (LinearMap.mem_ker.mpr ((map_add d u v).trans cancel))
  obtain ⟨i,hi,o,ho,eq⟩ := Submodule.mem_sup.mp (separate d e I O complex sides z)
  have same : u - i = o - v := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm o i]
    exact (eq.trans hz).symm
  have common : u - i ∈ Finsupp.supported R R (I ∩ O) := by
    rw [Finsupp.supported_inter]
    refine ⟨Submodule.sub_mem _ hu hi.1, ?_⟩
    rw [same]
    exact Submodule.sub_mem _ ho.1 hv
  have h : Finsupp.supported R R (I ∩ O) ≤ (q.comp d).ker := by
    rw [Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,rfl⟩
    exact LinearMap.mem_ker.mpr (shared a ha)
  have kill := LinearMap.mem_ker.mp (h common)
  rwa [LinearMap.comp_apply, map_sub, LinearMap.mem_ker.mp hi.2, sub_zero] at kill

end ChainArgument

variable (Γ : Type*) [Group Γ] {M : Type*} [AddCommGroup M]
local notation "Λ" => MonoidAlgebra ℚ Γ
variable [Module (MonoidAlgebra ℚ Γ) M]

/-- A local cubical subcomplex, its cut, and a class map on the seam. -/
structure CubicalCut (M : Type*) [AddCommGroup M] [Module (MonoidAlgebra ℚ Γ) M] where
  A : Type
  B : Type
  C : Type
  finite : Finite C
  faces : A ↪ Face
  cubes : C ↪ Cube
  d : (A →₀ Λ) →ₗ[Λ] B →₀ Λ
  e : (C →₀ Λ) →ₗ[Λ] A →₀ Λ
  complex : ∀ z, d (e z) = 0
  cycles : ∀ x, ordinary d x = 0 → Closed (Finsupp.mapDomain faces x)
  inc : ∀ z, Grid.boundary (Finsupp.mapDomain cubes z) =
    Finsupp.mapDomain faces (ordinary e z)
  units : ∀ c a, e (Finsupp.single c 1) a ≠ 0 → IsUnit (e (Finsupp.single c 1) a)
  conn : ConnectedOutside faces cubes
  inside : Set A
  outside : Set A
  sides : ∀ c, e (Finsupp.single c 1) ∈ Finsupp.supported Λ Λ inside ∨
                e (Finsupp.single c 1) ∈ Finsupp.supported Λ Λ outside
  q : (B →₀ Λ) →ₗ[Λ] M
  shared : ∀ a ∈ inside ∩ outside, q (d (Finsupp.single a 1)) = 0

/-- A local realization of an overlap class together with its two caps.
No global chain comparison or compatible exhaustion is needed. -/
structure Caps (w : M) extends CubicalCut Γ M where
  u : A →₀ Λ
  v : A →₀ Λ
  hu : u ∈ Finsupp.supported Λ Λ inside
  hv : v ∈ Finsupp.supported Λ Λ outside
  cancel : d u + d v = 0
  reads : q (d u) = w

theorem Caps.vanish {Γ : Type*} [Group Γ] [Module (MonoidAlgebra ℚ Γ) M]
    {w : M} (P : Caps Γ w) (hi : LocallyIndicable Γ) : w = 0 := by
  let _ := P.finite
  have h := twisted_exact hi P.d P.e P.faces P.cubes P.complex P.cycles P.inc P.units P.conn
  exact P.reads.symm.trans (caps_vanish P.d P.e P.inside P.outside P.complex h P.sides
    P.q P.shared P.u P.v P.hu P.hv P.cancel)

universe u
open Projective CutLabels CategoryTheory GrpCat

theorem of_caps {G J S Γ : Type u} [Group G] [Group J] [Group S] [Group Γ]
    {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J} {T : Type*}
    (p : IsPushout (ofHom i) (ofHom j) (ofHom φ) (ofHom ψ))
    (B : S ≃* FreeGroup T) (hi : LocallyIndicable Γ)
    (caps : ∀ w, Projective.boundary (rho (φ.comp i)) w = 0 →
      signed (agree_of_isPushout p) w = 0 → Nonempty (Caps Γ w)) :
    Nonempty (LiftedPaths.KernelPeriods φ) := by
  apply of_pushout p B
  intro w hw hz
  obtain ⟨P⟩ := caps w hw hz
  exact P.vanish hi

end
end Quadrisecants.LiftedSplit
