module

public import WildKnot.ChamberH0
public import WildKnot.GraphEnergyPaste

@[expose] public section

/-!
A quantitative Mayer–Vietoris estimate.  One needs a bound on H₀ of the
overlap, but no hypothesis on its H₁.  We also record that the cost of a
good cover depends only on the first angular coordinate.
-/

namespace WildKnot
open Set Topology Chains Module
noncomputable section

theorem MV.Short.rank_upper {A B C : MV.Chain} {F : MV.Map A B} {G : MV.Map B C}
    (s : MV.Short F G) [Module.Finite Coeff B.H₁] [Module.Finite Coeff A.H₀] :
    finrank Coeff C.H₁ ≤ finrank Coeff B.H₁ + finrank Coeff A.H₀ := by
  let : Module.Finite Coeff C.H₁ := s.finite₁
  obtain ⟨δ,hd⟩ := s.connecting
  rw [← δ.finrank_range_add_finrank_ker,hd.linearMap_ker_eq,add_comm]
  exact Nat.add_le_add G.induced.finrank_range_le (Submodule.finrank_le _)

theorem Chains.Cells.Part.rank_upper {D : Cells} (V U : D.Part)
    [Module.Finite Coeff V.H₁] [Module.Finite Coeff U.H₁]
    [Module.Finite Coeff (V.inter U).complex.H₀] :
    finrank Coeff (V.union U).H₁ ≤
      finrank Coeff V.H₁ + finrank Coeff U.H₁ + finrank Coeff (V.inter U).complex.H₀ := by
  let : Module.Finite Coeff (V.complex.prod U.complex).H₁ :=
    Module.Finite.equiv (V.complex.prodEquiv U.complex).symm
  have h := (V.short U).rank_upper
  rw [(V.complex.prodEquiv U.complex).finrank_eq,finrank_prod] at h
  exact h

namespace Energy
theorem paste_bound {Y : Type} [TopologicalSpace Y] {X W I : Set Y}
    (p : C(↥X,Target)) (r : ℕ)
    (hw : W ⊆ X) (hi : I ⊆ X) (cov : X ⊆ interior W ∪ interior I)
    [Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion hw)) r).all.H₁]
    [Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion hi)) r).all.H₁]
    [Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.complex.H₀] :
    finrank Coeff (cells p r).all.H₁ ≤
    finrank Coeff (cells (p.comp (ContinuousMap.inclusion hw)) r).all.H₁ +
    finrank Coeff (cells (p.comp (ContinuousMap.inclusion hi)) r).all.H₁ +
    finrank Coeff (cells (p.comp (ContinuousMap.inclusion
      (show W ∩ I ⊆ X from inter_subset_left.trans hw))) r).all.complex.H₀ := by
  let V := part p r (Subtype.val ⁻¹' W)
  let U := part p r (Subtype.val ⁻¹' I)
  let : Module.Finite Coeff V.H₁ := Module.Finite.equiv (inclusionEquiv r p hw)
  let : Module.Finite Coeff U.H₁ := Module.Finite.equiv (inclusionEquiv r p hi)
  let : Module.Finite Coeff (V.inter U).complex.H₀ :=
    Module.Finite.equiv (interGauge p r hw hi).equiv₀
  rw [← (ambientPairRefinement p r cov).equiv.finrank_eq,
    (inclusionEquiv r p hw).finrank_eq,(inclusionEquiv r p hi).finrank_eq,
    (interGauge p r hw hi).equiv₀.finrank_eq]
  exact V.rank_upper U

/-- A change of the second phase has no effect on the cost of the cover. -/
theorem GoodCover.same_cost {X : Type} [TopologicalSpace X] {p : C(X,Target)}
    (A : GoodCover p) (p' : C(X,Target)) (hp : ∀ x, (p' x).1 = (p x).1) :
    ∃ A' : GoodCover p', A'.cost = A.cost := by
  refine ⟨{
    J := A.J
    U := A.U
    isOpen := A.isOpen
    cover := A.cover
    simple := A.simple
    overlap := A.overlap
    g := A.g
    lifts := fun i x => (A.lifts i x).trans (hp x.val).symm
    bound := A.bound },rfl⟩

end Energy
end
end WildKnot
