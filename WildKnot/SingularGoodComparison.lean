module

public import WildKnot.SingularGoodCover
public import WildKnot.SingularFiniteComparison

@[expose] public section

/-!
# Comparison on an angular good cover

An ordinary finite good cover with bounded local lifts yields the required
cone identities for the completed small singular chains. No uniform bound
on the number of simplices in a filling is needed.
-/

namespace WildKnot.Energy.GoodCover
noncomputable section
open Set PathBar PathBar.Total Chains

variable {X : Type} [TopologicalSpace X] {p : C(X,Target)} (A : GoodCover p) (r : ℕ)

theorem cone_identity (i : A.J) (a : inside (A.U i)) :
    onFaces p r ((A.H r i).linear (atom (wt₁ p r) a.val)) +
    (A.K r i).linear (onArrows p r (atom (wt₁ p r) a.val)) =
      atom (wt₁ p r) a.val := by
  rw [A.H_atom,triangle_atom]
  have hv : onArrows p r (atom (wt₁ p r) a.val) =
      transport p angleRoutes (character r) a.val.p • atom (wt₀ p r) a.val.finish -
      atom (wt₀ p r) a.val.start := vertex_atom r p a.val.p
  rw [hv,map_sub,map_smul,A.K_atom r i ⟨a.val.start,start_mem a.property⟩,
    A.K_atom r i ⟨a.val.finish,finish_mem a.property⟩,smul_neg]
  abel

theorem overlap_reduction (i j : A.J) (x : ↥(A.U i ∩ A.U j)) (y : X) (hy : y ∉ range A.root) :
    (onArrows p r ((A.paths r i j).linear (atom (wt₀ p r) x.val))).val y =
      (atom (wt₀ p r) x.val).val y := by
  classical
  have hv : onArrows p r (atom (wt₁ p r) (A.toRoot x)) =
      transport p angleRoutes (character r) (A.toRoot x).p •
      atom (wt₀ p r) (A.root (A.pairOf x)) - atom (wt₀ p r) x.val :=
    vertex_atom r p (A.toRoot x).p
  have h : y ≠ A.root (A.pairOf x) := fun e => hy ⟨_,e.symm⟩
  rw [A.paths_atom,map_neg,hv,Submodule.coe_neg,Pi.neg_apply,Submodule.coe_sub,Pi.sub_apply,
    Submodule.coe_smul,Pi.smul_apply,atom_val,ite_eq_right h,smul_zero,zero_sub,neg_neg]

def coneCover : (A.narrow r).ConeCover where
  J := A.J
  W i := part p r (A.U i)
  cover _ h := h
  s := A.loss r
  nonpos := A.nonpos r
  H := A.H r
  K := A.K r
  paths := A.paths r
  roots := range A.root
  roots_finite := Set.finite_range _
  support i a ha f hf := by
    let x : inside (A.U i) := ⟨a,ha⟩
    have he : f = (A.chart i).cone x :=
      sparseColumn_support _ _ _ (A.H_bound r i) x f hf
    rw [he]
    exact ⟨i,(A.chart i).cone_inside x⟩
  cones i a ha := A.cone_identity r i ⟨a,ha⟩
  both i j x hx y hy := by
    let z : ↥(A.U i ∩ A.U j) := ⟨x,hx⟩
    have he : y = A.toRoot z := sparseColumn_support _ _ _ (A.paths_bound r i j) z y hy
    rw [he]
    exact ⟨(A.toRoot_inside z).trans inter_subset_left,
      (A.toRoot_inside z).trans inter_subset_right⟩
  reduce i j x hx y hy := A.overlap_reduction r i j ⟨x,hx⟩ y hy

/-- Inclusion of finite small chains induces an equivalence in degree one. -/
def completionEquiv : (A.narrow r).finiteComplex.H₁ ≃ₗ[Coeff] (A.narrow r).H₁ :=
  (A.coneCover r).completionEquiv

end
end WildKnot.Energy.GoodCover
