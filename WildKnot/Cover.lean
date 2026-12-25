module

public import WildKnot.Pattern

@[expose] public section

/-!
# Transfer on the lifted presentation

Index the sheets by Fin r. The p-arcs stay on the same sheet and each b-arc
uses a permutation σ. We do not need transitivity. The cyclic permutation
is the intended case. Sheet labels in the rows record each prefix of the
corresponding word in the presentation.
-/

namespace WildKnot.Cover
open Pattern
noncomputable section

variable {r : ℕ} (σ : Equiv.Perm (Fin r)) (T S : Coeff)

abbrev Edge (r : ℕ) := Fin r × Arc
abbrev Edges (r : ℕ) := Edge r → Coeff

def edge (j : Fin r) (a : Arc) : Edges r := Pi.single (j,a) 1

def vertex (j : Fin r) : Vec r := Pi.single j 1

def ends (j : Fin r) (a : Arc) : Vec r :=
  if a.val < 6 then (T-1) • vertex j else S • vertex (σ j) - vertex j

def boundary : Edges r →ₗ[Coeff] Vec r :=
  ∑ e : Edge r, (LinearMap.proj e : Edges r →ₗ[Coeff] Coeff).smulRight (ends σ T S e.1 e.2)

@[simp] theorem boundary_edge (j : Fin r) (a : Arc) :
    boundary σ T S (edge j a) = ends σ T S j a := by
  simp [boundary, edge, LinearMap.sum_apply, Pi.single_apply]

def relation (j : Fin r) : Arc → Edges r :=
  ![edge j 1 - (S • edge (σ j) 0 + (1-T) • edge j 6),
    edge j 2 - (T⁻¹ • edge j 1 + (1-T⁻¹) • edge j 4),
    edge j 3 - (S⁻¹ • edge (σ.symm j) 2 - ((1-T)*S⁻¹) • edge (σ.symm j) 6),
    edge j 4 - (T⁻¹ • edge j 3 + (1-T⁻¹) • edge j 2),
    edge j 5 - (S • edge (σ j) 4 + (1-T) • edge j 6),
    edge j 0 - (T • edge j 5 + (1-T) • edge j 1),
    edge j 7 - (T⁻¹ • edge j 6 - T⁻¹ • (edge j 2 - S • edge (σ j) 2)),
    edge j 8 - (T • edge j 7 + (edge j 5 - S • edge (σ j) 5)),
    edge j 6 - (T • edge j 8 + (edge j 1 - S • edge (σ j) 1))]

def relations : Submodule Coeff (Edges r) :=
  Submodule.span Coeff (Set.range fun e : Edge r => relation σ T S e.1 e.2)

def cycles : Submodule Coeff (Edges r) := LinearMap.ker (boundary σ T S)

abbrev H₁ := ↥(cycles σ T S) ⧸ (relations σ T S).comap (cycles σ T S).subtype

theorem chain_condition (ht : T ≠ 0) (hs : S ≠ 0) :
    relations σ T S ≤ cycles σ T S := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨j,a⟩,rfl⟩
  rw [SetLike.mem_coe, cycles, LinearMap.mem_ker]
  fin_cases a <;> simp [relation,ends] <;> funext i <;> simp <;> field_simp <;> ring

def project : Edges r →ₗ[Coeff] C₁ :=
  ∑ e : Edge r, (LinearMap.proj e : Edges r →ₗ[Coeff] Coeff).smulRight (Pattern.basis e.2)

@[simp] theorem project_edge (j : Fin r) (a : Arc) : project (edge j a) = Pattern.basis a := by
  simp [project, edge, LinearMap.sum_apply, Pi.single_apply]

theorem project_relation (j : Fin r) (a : Arc) :
    project (relation σ T S j a) = rows T S Pattern.basis a := by
  fin_cases a <;> simp [relation, rows] <;> funext i <;> simp <;> ring

theorem project_boundaries :
    relations σ T S ≤ (boundaries T S).comap project := by
  rw [relations, Submodule.span_le]
  rintro _ ⟨⟨j,a⟩,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, project_relation]
  exact Submodule.subset_span (Set.mem_range_self _)

def transfer (r : ℕ) : C₁ →ₗ[Coeff] Edges r :=
  ∑ a : Arc, (LinearMap.proj a : C₁ →ₗ[Coeff] Coeff).smulRight (∑ j : Fin r, edge j a)

theorem project_transfer (x : C₁) : project (transfer r x) = (r : Coeff) • x := by
  simp only [transfer, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
    map_sum, map_smul, project_edge, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  funext a
  simp [Pattern.basis, Finset.sum_apply, Pi.single_apply, nsmul_eq_mul, mul_comm]

theorem boundary_sum (a : Arc) :
    boundary σ T S (∑ j : Fin r, edge j a) =
      meridians T S a • ∑ j : Fin r, vertex j := by
  simp only [map_sum, boundary_edge, ends]
  split_ifs with ha
  · rw [← Finset.smul_sum]
    fin_cases a <;> first | rfl | contradiction
  · have h : meridians T S a = S-1 := by fin_cases a <;> first | rfl | contradiction
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Equiv.sum_comp σ vertex, h, sub_smul, one_smul]

theorem transfer_cycle (x : C₁) (hx : x ∈ Pattern.cycles T S) :
    transfer r x ∈ cycles σ T S := by
  rw [cycles, LinearMap.mem_ker]
  rw [Pattern.cycles, LinearMap.mem_ker] at hx
  simp only [pairing, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    smul_eq_mul] at hx
  rw [transfer, LinearMap.sum_apply, map_sum]
  simp only [LinearMap.smulRight_apply, LinearMap.proj_apply,
    map_smul, boundary_sum, smul_smul, ← Finset.sum_smul]
  simp_rw [mul_comm (x _)]
  rw [hx, zero_smul]

/-- A transfer argument entirely in the finite presentation complex.
Only the projection of boundaries is needed, so the transfer is used on cycles. -/
theorem survives (hr : 0 < r) (hn : Nontrivial (Pattern.H₁ T S)) :
    Nontrivial (H₁ σ T S) := by
  let : CharZero Coeff := charZero_of_injective_algebraMap (algebraMap ℚ Coeff).injective
  obtain ⟨u,hu⟩ := exists_ne (0 : Pattern.H₁ T S)
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  let y : cycles σ T S := ⟨transfer r x.val, transfer_cycle σ T S _ x.property⟩
  refine ⟨⟨Submodule.Quotient.mk y, 0, fun hy => hu ?_⟩⟩
  rw [Submodule.Quotient.mk_eq_zero] at hy ⊢
  have h : project (transfer r x.val) ∈ boundaries T S := project_boundaries σ T S hy
  rw [project_transfer] at h
  have hr' : (r : Coeff) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  change x.val ∈ boundaries T S
  simpa only [inv_smul_smul₀ hr'] using (boundaries T S).smul_mem (r : Coeff)⁻¹ h

theorem both (hr : 0 < r) :
    Nontrivial (H₁ σ t (s 1)) ∧ Nontrivial (H₁ σ t⁻¹ (s 1)⁻¹) :=
  ⟨survives σ _ _ hr Pattern.both.1, survives σ _ _ hr Pattern.both.2⟩

end
end WildKnot.Cover
