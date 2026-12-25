module

public import WildKnot.Mayer
public import WildKnot.Obstruction
public import WildKnot.Subcomplex

@[expose] public section

/-!
# Mayer–Vietoris and changes of axis

The compact pieces need uniform bounds on the numbers of one-cells.
The interior may be infinite. Finiteness of its homology follows from the
exact sequence and finiteness of the homology of the full complement.
-/

namespace WildKnot.MV
open Module

namespace Chain

variable (A : Chain)

/-- A bound in terms of the one-cells, uniform in the boundary matrices. -/
theorem cell_bound [Module.Finite Coeff A.C₁] :
    Module.Finite Coeff A.H₁ ∧ finrank Coeff A.H₁ ≤ finrank Coeff A.C₁ := by
  let q : A.cycles →ₗ[Coeff] A.H₁ := A.boundaries.mkQ
  have hq : Function.Surjective q := Submodule.Quotient.mk_surjective _
  have hf := Module.Finite.of_surjective q hq
  exact ⟨hf,(LinearMap.finrank_le_finrank_of_surjective hq).trans
    (LinearMap.finrank_le_finrank_of_injective A.cycles.subtype_injective)⟩

/-- A choice of coordinates for a finite-dimensional first homology. -/
noncomputable def coords [Module.Finite Coeff A.H₁] :
    A.H₁ ≃ₗ[Coeff] Vec (finrank Coeff A.H₁) :=
  (finBasis Coeff A.H₁).equivFun

end Chain

namespace Short

variable {A W J C : Chain} {F : Map A (W.prod J)} {G : Map (W.prod J) C}
  (h : Short F G)
include h

theorem presentation [Module.Finite Coeff A.H₁] [Module.Finite Coeff W.H₁]
    [Module.Finite Coeff C.H₁] (h₀ : Function.Surjective A.d₁) {cost : ℕ}
    (ha : finrank Coeff A.H₁ ≤ cost) (hw : finrank Coeff W.H₁ ≤ cost) :
    Module.Finite Coeff J.H₁ ∧ Presentation cost (finrank Coeff J.H₁) (finrank Coeff C.H₁) := by
  let : Module.Finite Coeff J.H₁ :=
    (gluing_bounds _ _ h.exact_prod (h.surj_prod h₀)).1
  let b := (W.prodEquiv J).trans (W.coords.prodCongr J.coords)
  exact ⟨inferInstance, _, _, ha, hw, F.coord A.coords b, G.coord b C.coords,
    h.exact_coord _ _ _, h.surj_coord _ _ h₀⟩

theorem presentation_of_cells [Module.Finite Coeff A.C₁] [Module.Finite Coeff W.C₁]
    [Module.Finite Coeff C.H₁] (h₀ : Function.Surjective A.d₁) {cost : ℕ}
    (ha : finrank Coeff A.C₁ ≤ cost) (hw : finrank Coeff W.C₁ ≤ cost) :
    Module.Finite Coeff J.H₁ ∧ Presentation cost (finrank Coeff J.H₁) (finrank Coeff C.H₁) := by
  obtain ⟨hA,ha'⟩ := A.cell_bound
  obtain ⟨hW,hw'⟩ := W.cell_bound
  exact h.presentation h₀ (ha'.trans ha) (hw'.trans hw)

end Short

/-- Data for one cut. Only chain-level exactness and the one-cell bounds
on the two compact pieces are needed, together with the identification of
the total homology. -/
structure AxisCut (cost n : ℕ) where
  boundary : Chain
  exterior : Chain
  interior : Chain
  whole : Chain
  inc : Map boundary (exterior.prod interior)
  glue : Map (exterior.prod interior) whole
  short : Short inc glue
  zero : Function.Surjective boundary.d₁
  finite_boundary : Module.Finite Coeff boundary.C₁
  finite_exterior : Module.Finite Coeff exterior.C₁
  bound_boundary : finrank Coeff boundary.C₁ ≤ cost
  bound_exterior : finrank Coeff exterior.C₁ ≤ cost
  total : whole.H₁ ≃ₗ[Coeff] Vec n

namespace AxisCut

variable {cost m n : ℕ} (P : AxisCut cost m)

theorem presentation : Module.Finite Coeff P.interior.H₁ ∧
    Presentation cost (finrank Coeff P.interior.H₁) m := by
  let : Module.Finite Coeff P.boundary.C₁ := P.finite_boundary
  let : Module.Finite Coeff P.exterior.C₁ := P.finite_exterior
  let : Module.Finite Coeff P.whole.H₁ := Module.Finite.equiv P.total.symm
  have h := P.short.presentation_of_cells P.zero P.bound_boundary P.bound_exterior
  rw [P.total.finrank_eq] at h
  simpa [Vec] using h

/-- Matching the interiors does not require making compatible choices of bases. -/
theorem common (Q : AxisCut cost n)
    (e : P.interior.H₁ ≃ₗ[Coeff] Q.interior.H₁) :
    ∃ c, Presentation cost c m ∧ Presentation cost c n := by
  refine ⟨_,P.presentation.2,?_⟩
  rw [e.finrank_eq]
  exact Q.presentation.2

end AxisCut

/-- This is the precise data used by AxisData.common. A single bound on the
one-cell counts suffices for the whole sequence. -/
theorem common_of_cuts {f g : ℕ → ℕ} (cost : ℕ)
    (P : ∀ r, AxisCut cost (f r)) (Q : ∀ r, AxisCut cost (g r))
    (e : ∀ r, (P r).interior.H₁ ≃ₗ[Coeff] (Q r).interior.H₁) :
    ∃ b, ∀ r, ∃ c, Presentation b c (f r) ∧ Presentation b c (g r) :=
  ⟨cost, fun r => (P r).common (Q r) (e r)⟩

open Chains

/-- The chain sequence and the bound on intersection cells both follow
from a cover by subcomplexes with a bounded number of exterior edges. -/
noncomputable def AxisCut.ofParts {D : Cells} (U V : D.Part) {cost n : ℕ}
    (hfin : U.S₁.Finite) (hbound : U.S₁.ncard ≤ cost)
    (h₀ : Function.Surjective (U.inter V).complex.d₁)
    (total : (U.union V).H₁ ≃ₗ[Coeff] Vec n) : AxisCut cost n where
  boundary := (U.inter V).complex
  exterior := U.complex
  interior := V.complex
  whole := (U.union V).complex
  inc := U.fromInter V
  glue := U.toUnion V
  short := U.short V
  zero := h₀
  finite_boundary := supported_finite _ _ (hfin.subset Set.inter_subset_left)
  finite_exterior := supported_finite _ _ hfin
  bound_boundary := by
    have hi : (U.inter V).S₁ ⊆ U.S₁ := Set.inter_subset_left
    let : Fintype (U.inter V).S₁ := (hfin.subset hi).fintype
    change finrank Coeff (supported D.w₁ (U.inter V).S₁) ≤ _
    rw [(finiteEquiv _ _ (hfin.subset hi)).finrank_eq,finrank_pi,Set.fintypeCard_eq_ncard]
    exact (Set.ncard_le_ncard hi hfin).trans hbound
  bound_exterior := by
    let : Fintype U.S₁ := hfin.fintype
    change finrank Coeff (supported D.w₁ U.S₁) ≤ _
    rw [(finiteEquiv _ _ hfin).finrank_eq,finrank_pi,Set.fintypeCard_eq_ncard]
    exact hbound
  total := total

end WildKnot.MV
