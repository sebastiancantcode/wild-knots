module

public import WildKnot.BoundedNerveProject
public import WildKnot.FiniteCompatible

@[expose] public section

/-!
# Uniform costs of a finite cover

Bounds in degrees zero and one use only the number of roots and the
number of patches. In particular the transport coefficients, the loss of
the cone operators and the sizes of their columns may depend on the
exponent.
-/

namespace WildKnot
open Module Chains
noncomputable section

namespace Chains.Cells.Part
variable {D : Cells} (V : D.Part)

/-- The roots need only contain the support of a representative of every
class. Some roots can lie outside the piece under consideration. -/
theorem roots_bound (E : Set D.I₀) (hE : E.Finite)
    (h : ∀ x : V.complex.C₀, ∃ p : V.complex.C₁,
      (x - V.complex.d₁ p).val ∈ supported D.w₀ E) :
    Module.Finite Coeff V.complex.H₀ ∧ finrank Coeff V.complex.H₀ ≤ E.ncard := by
  let S := V.S₀ ∩ E
  have hs : S.Finite := hE.subset Set.inter_subset_right
  let q := (LinearMap.range V.complex.d₁).mkQ.comp
    (Submodule.inclusion (supported_mono D.w₀ (show S ⊆ V.S₀ from Set.inter_subset_left)))
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x,rfl⟩ := Submodule.mkQ_surjective (LinearMap.range V.complex.d₁) y
    obtain ⟨p,hp⟩ := h x
    have hu : (x - V.complex.d₁ p).val ∈ supported D.w₀ S := by
      intro i hi
      by_cases he : i ∈ E
      · exact (x - V.complex.d₁ p).property i (fun a => hi ⟨a,he⟩)
      · exact hp i he
    refine ⟨⟨_,hu⟩,?_⟩
    change (LinearMap.range V.complex.d₁).mkQ (x - V.complex.d₁ p) = _
    have hz : (LinearMap.range V.complex.d₁).mkQ (V.complex.d₁ p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨p,rfl⟩
    rw [map_sub,hz,sub_zero]
  have : Module.Finite Coeff (supported D.w₀ S) := supported_finite _ _ hs
  refine ⟨Module.Finite.of_surjective q hq, (LinearMap.finrank_le_finrank_of_surjective hq).trans ?_⟩
  let : Fintype S := hs.fintype
  rw [(finiteEquiv _ _ hs).finrank_eq,finrank_pi,Set.fintypeCard_eq_ncard]
  exact Set.ncard_le_ncard Set.inter_subset_right hE

namespace ConeCover
open Nerve Partition
variable {V} (A : V.ConeCover)

theorem pair_bound (i j : A.J) :
    Module.Finite Coeff ((A.W i).inter (A.W j)).complex.H₀ ∧
    finrank Coeff ((A.W i).inter (A.W j)).complex.H₀ ≤ A.roots.ncard := by
  apply roots_bound _ _ A.roots_finite
  intro x
  exact ⟨⟨(A.paths i j).linear x.val,(A.paths i j).maps_supported (A.both i j) x.property⟩,
    ((A.W i).inter (A.W j)).reduced_vertex A.roots (A.paths i j)
      (A.reduce i j) x.val x.property⟩

def cost := Fintype.card A.J ^ 2 * A.roots.ncard

include A in
theorem one_bound :
    Module.Finite Coeff V.H₁ ∧ finrank Coeff V.H₁ ≤ A.cost := by
  have hf (i) := V.boundsIn_of_cones (A.W i) (A.H i) (A.K i) (A.support i) (A.cones i)
  obtain ⟨h,hb⟩ := V.cover_bound A.W A.cover hf (fun i j => (A.pair_bound i j).1)
  refine ⟨h,hb.trans ?_⟩
  have he := Finset.sum_le_sum (s := Finset.univ)
    (fun (p : A.J × A.J) _ => (A.pair_bound p.1 p.2).2)
  simpa [cost,pow_two] using he

/-- For the vertex estimate also cover vertices, and use paths that
remain in the piece. -/
theorem zero_bound (cover₀ : ∀ x ∈ V.S₀, ∃ i, x ∈ (A.W i).S₀)
    (sub : ∀ i, (A.W i).S₁ ⊆ V.S₁) :
    Module.Finite Coeff V.complex.H₀ ∧ finrank Coeff V.complex.H₀ ≤ A.roots.ncard := by
  apply roots_bound _ _ A.roots_finite
  intro x
  let z i := pointPart A.W i x.val
  have hz (i) : z i ∈ supported D.w₀ ((A.W i).inter (A.W i)).S₀ := by
    change z i ∈ supported D.w₀ ((A.W i).S₀ ∩ (A.W i).S₀)
    rw [Set.inter_self]
    exact piece_mem D.w₀ (fun i => (A.W i).S₀) x.val i
  let p i := (A.paths i i).linear (z i)
  have hp (i) : p i ∈ supported D.w₁ V.S₁ :=
    supported_mono D.w₁ (Set.inter_subset_left.trans (sub i))
      ((A.paths i i).maps_supported (A.both i i) (hz i))
  refine ⟨⟨∑ i, p i,(supported _ _).sum_mem (fun i _ => hp i)⟩,?_⟩
  have he (i) : z i - D.d₁.linear (p i) ∈ supported D.w₀ A.roots :=
    ((A.W i).inter (A.W i)).reduced_vertex A.roots (A.paths i i)
      (A.reduce i i) (z i) (hz i)
  have ht : ∑ i, z i = x.val := total D.w₀ (fun i => (A.W i).S₀) x.val
    (fun j hj => cover₀ j (by_contra fun h => hj (x.property j h)))
  have hb := (supported D.w₀ A.roots).sum_mem (t := Finset.univ) (fun i _ => he i)
  rw [Finset.sum_sub_distrib,ht,← map_sum] at hb
  exact hb

end ConeCover
end Chains.Cells.Part

/-- Realize the finite Mayer–Vietoris comparison data using two covers. -/
def FiniteAxisPiece.ofCones {D : Cells} {A : MV.Chain} {cost : ℕ} (U V : D.Part)
    (outside : U.ConeCover) (boundary : (U.inter V).ConeCover)
    (cover₀ : ∀ x ∈ (U.inter V).S₀, ∃ i, x ∈ (boundary.W i).S₀)
    (sub : ∀ i, (boundary.W i).S₁ ⊆ (U.inter V).S₁)
    (h₀ : boundary.roots.ncard ≤ cost) (h₁ : boundary.cost ≤ cost)
    (h₂ : outside.cost ≤ cost) (whole : (U.union V).H₁ ≃ₗ[Coeff] A.H₁) :
    FiniteAxisPiece A cost where
  D := D
  U := U
  V := V
  finite_zero := (boundary.zero_bound cover₀ sub).1
  bound_zero := (boundary.zero_bound cover₀ sub).2.trans h₀
  finite_boundary := boundary.one_bound.1
  finite_exterior := outside.one_bound.1
  bound_boundary := boundary.one_bound.2.trans h₁
  bound_exterior := outside.one_bound.2.trans h₂
  whole := whole

end
end WildKnot
