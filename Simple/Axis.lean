module

public import WildKnot.AxisComparison

@[expose] public section

/-!
# Changing the axis without a global finiteness assumption

The exterior and overlap have finite-dimensional homology in the
relevant degrees. Hence the whole complement has finite-dimensional
first homology exactly when the common interior does. In the infinite
case both finranks are zero. The construction ensures that all of its
chosen witnesses have finite ranks at every index.
-/

namespace WildKnot.Simple
open Topology Module
noncomputable section

def counts (K : Curves) (q : AngularAxis) (n : ℕ) :=
  finrank Coeff (Energy.system K q (n+1)).H₁

private theorem glue_finite {A B C : MV.Chain} {F : MV.Map A B} {G : MV.Map B C}
    (h : MV.Short F G) [Module.Finite Coeff B.H₁] [Module.Finite Coeff A.H₀] :
    Module.Finite Coeff C.H₁ := by
  obtain ⟨δ,hd⟩ := h.connecting
  have he : Function.Exact G.induced δ.rangeRestrict := by
    intro x
    rw [← hd x]
    exact ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩
  exact Module.Finite.of_exact he (LinearMap.range_eq_top.mp δ.range_rangeRestrict)

theorem finite_iff {A : MV.Chain} {cost : ℕ} (P : FiniteAxisPiece A cost) :
    Module.Finite Coeff A.H₁ ↔ Module.Finite Coeff P.V.H₁ := by
  have : Module.Finite Coeff (P.U.inter P.V).complex.H₀ := P.finite_zero
  have : Module.Finite Coeff (P.U.inter P.V).H₁ := P.finite_boundary
  have : Module.Finite Coeff P.U.H₁ := P.finite_exterior
  let e := P.U.complex.prodEquiv P.V.complex
  constructor
  · intro hf
    have : Module.Finite Coeff (P.U.union P.V).H₁ := Module.Finite.equiv P.whole.symm
    have := (P.U.short P.V).rank_bounds.1
    have : Module.Finite Coeff (P.U.H₁ × P.V.H₁) := Module.Finite.equiv e
    exact Module.Finite.of_surjective (LinearMap.snd Coeff P.U.H₁ P.V.H₁)
      (fun x => ⟨(0,x),rfl⟩)
  · intro hf
    have := Module.Finite.equiv e.symm
    have := glue_finite (P.U.short P.V)
    exact Module.Finite.equiv P.whole

/-- Two axes on one knot have a common interior. The finite outer pieces
and finite overlap bound the change of rank uniformly in the index. -/
theorem change {K : Curves} (he : IsEmbedding K) {q p : AngularAxis}
    (hq : AngularAxis.valid K q) (hp : AngularAxis.valid K p) :
    Close (counts K q) (counts K p) := by
  obtain ⟨s,g,B,hk,hd,hg⟩ := AngularAxis.common he hq hp
  let A := Energy.ExteriorCut.choose hk
  have hq' := hd.trans Set.inter_subset_left
  have hp' := hd.trans Set.inter_subset_right
  let cost := max (A.cost q hq') (A.cost p hp')
  refine ⟨3 * cost,fun n => ?_⟩
  let U : FiniteAxisPiece (Energy.system K q (n+1)) cost :=
    A.axisPiece q hq' (n+1) (le_max_left _ _)
  let V : FiniteAxisPiece (Energy.system K p (n+1)) cost :=
    A.axisPiece p hp' (n+1) (le_max_right _ _)
  let e : U.V.H₁ ≃ₗ[Coeff] V.V.H₁ := Energy.innerPartEquiv K hq' hp' g B hg (n+1)
  have hf : Module.Finite Coeff (Energy.system K q (n+1)).H₁ ↔
      Module.Finite Coeff (Energy.system K p (n+1)).H₁ := by
    rw [finite_iff U,finite_iff V]
    exact ⟨fun _ => Module.Finite.equiv e,fun _ => Module.Finite.equiv e.symm⟩
  by_cases hu : Module.Finite Coeff (Energy.system K q (n+1)).H₁
  · have hv := hf.mp hu
    obtain ⟨hu₁,hu₂⟩ := U.bounds hu
    obtain ⟨hv₁,hv₂⟩ := V.bounds hv
    rw [e.finrank_eq] at hu₁ hu₂
    unfold counts
    omega
  · have hv := mt hf.mpr hu
    simp [counts,finrank_of_not_finite hu,finrank_of_not_finite hv]

end
end WildKnot.Simple
