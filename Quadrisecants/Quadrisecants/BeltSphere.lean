import Quadrisecants.Belt
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! The thickened hemispheres retract to the two disks, while their
intersection retracts to the equator. A radial change of norm identifies
the cylinder boundary with the Euclidean two-sphere. -/

namespace Quadrisecants.Belt

noncomputable section

open Set Metric ContinuousMap

private theorem slide {P : Set S} {f g : ContinuousMap P P}
    (hf : ∀ x : P, (f x).val.val.1 = x.val.val.1)
    (hg : ∀ x : P, (g x).val.val.1 = x.val.val.1)
    (h : ∀ (x : P) (r : unitInterval),
      ∃ y : P, y.val.val =
        (x.val.val.1, (1 - (r : ℝ)) * (f x).val.val.2 + r * (g x).val.val.2)) :
    f.Homotopic g := by
  choose y hy using h
  refine ⟨{ toFun := fun v => y v.2 v.1
            continuous_toFun := ?_
            map_zero_left := ?_
            map_one_left := ?_ }⟩
  · apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous fun v : unitInterval × P => (y v.2 v.1).val.val
    simp only [hy]
    fun_prop
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    simp only [hy, show ((0 : unitInterval) : ℝ) = 0 from rfl,
      sub_zero, one_mul, zero_mul, add_zero]
    exact Prod.ext (hf x).symm rfl
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    simp only [hy, show ((1 : unitInterval) : ℝ) = 1 from rfl,
      sub_self, zero_mul, one_mul, zero_add]
    exact Prod.ext (hg x).symm rfl

/-- The actual projection onto the longitude is a homotopy equivalence,
with the inclusion of the equator as inverse. -/
def overlapEquiv : ↥(upper ∩ lower) ≃ₕ C where
  toFun := ⟨longitude, continuous_longitude⟩
  invFun := ⟨includeEquator, continuous_includeEquator⟩
  right_inv := Homotopic.refl (ContinuousMap.id C)
  left_inv := by
    apply slide (fun _ => rfl) (fun _ => rfl)
    intro x r
    let z := x.val.val.1
    let t := x.val.val.2
    have ht : -(1 / 2 : ℝ) < t ∧ t < 1 / 2 := x.property
    have h : -(1 / 2 : ℝ) < (r : ℝ) * t ∧ (r : ℝ) * t < 1 / 2 := by
      by_cases h : 0 ≤ t
      · exact ⟨(by norm_num : -(1/2 : ℝ) < 0).trans_le (mul_nonneg r.property.1 h),
          (mul_le_of_le_one_left h r.property.2).trans_lt ht.2⟩
      · have hrt : (r : ℝ) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos r.property.1 (le_of_not_ge h)
        exact ⟨ht.1.trans_le (by nlinarith [r.property.2]),
          hrt.trans_lt (by norm_num)⟩
    have hz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (side _ x.property)
    have hs : (z, (r : ℝ) * t) ∈ sphere (0 : ℂ × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, Prod.norm_mk, hz, Real.norm_eq_abs]
      exact max_eq_left (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
    refine ⟨⟨⟨_, hs⟩, h⟩, ?_⟩
    change (z, (r : ℝ) * t) = (z, (1 - (r : ℝ)) * 0 + r * t)
    simp

private theorem cap_contract (p : ℝ → Prop) (c : ℝ) (hc : |c| = 1) (hp : p c)
    (last : ∀ t, p t → |t| = 1 → t = c)
    (stay : ∀ t, p t → ∀ r : unitInterval, p ((1 - (r : ℝ)) * t + r * c)) :
    ContractibleSpace ↥{x : S | p x.val.2} := by
  let P := {x : S | p x.val.2}
  have cap (z : D) : (z.val, c) ∈ sphere (0 : ℂ × ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, Prod.norm_mk, Real.norm_eq_abs, hc]
    exact max_eq_right (mem_closedBall_zero_iff.mp z.property)
  let i : ContinuousMap D P := ⟨fun z => ⟨⟨_, cap z⟩, hp⟩, by fun_prop⟩
  let j : ContinuousMap P D :=
    ⟨fun x => diskProj x.val, continuous_diskProj.comp continuous_subtype_val⟩
  have hom : (ContinuousMap.id P).Homotopic (i.comp j) := by
    apply slide (fun _ => rfl) (fun _ => rfl)
    intro x r
    let z := x.val.val.1
    let t := x.val.val.2
    have hm : max ‖z‖ |t| = 1 := norm_eq x.val
    have ht : p t := x.property
    have h : (z, (1 - (r : ℝ)) * t + r * c) ∈ sphere (0 : ℂ × ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, Prod.norm_mk, Real.norm_eq_abs]
      apply le_antisymm
      · refine max_le ((le_max_left _ _).trans_eq hm) ?_
        have hle := (le_max_right _ _).trans_eq hm
        have hnr := sub_nonneg.mpr r.property.2
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, hc, abs_of_nonneg hnr, abs_of_nonneg r.property.1, mul_one]
        linarith only [mul_le_of_le_one_right hnr hle]
      · rcases le_max_iff.mp hm.ge with hz | htc
        · exact hz.trans (le_max_left _ _)
        · have e := last t ht (le_antisymm ((le_max_right _ _).trans_eq hm) htc)
          rw [e, show (1 - (r : ℝ)) * c + r * c = c by ring, hc]
          exact le_max_right _ _
    exact ⟨⟨⟨_, h⟩, stay t ht r⟩, rfl⟩
  let e : P ≃ₕ D := ⟨j, i, hom.symm, Homotopic.refl (ContinuousMap.id D)⟩
  let _ : ContractibleSpace D := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    ⟨0, mem_closedBall_self zero_le_one⟩
  exact e.contractibleSpace

theorem contractible_upper : ContractibleSpace upper := by
  refine cap_contract (fun t => -(1 / 2 : ℝ) < t) 1 abs_one (by norm_num) ?_ ?_
  · intro t ht he
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp he with h | h
    · exact h
    · linarith
  · intro t ht r
    rcases r.property.2.eq_or_lt with h | h
    · rw [h]
      norm_num
    · linarith [r.property.1, mul_lt_mul_of_pos_left ht (sub_pos.mpr h)]

theorem contractible_lower : ContractibleSpace lower := by
  refine cap_contract (fun t => t < (1 / 2 : ℝ)) (-1) (by norm_num) (by norm_num) ?_ ?_
  · intro t ht he
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp he with h | h
    · linarith
    · exact h
  · intro t ht r
    rcases r.property.2.eq_or_lt with h | h
    · rw [h]
      norm_num
    · linarith [r.property.1, mul_lt_mul_of_pos_left ht (sub_pos.mpr h)]

/-- Version with the loop valued in the overlap. The restriction to the
whole belt is precisely the pullback along the homotopy equivalence. -/
theorem extend_loop {Z : Type*} [TopologicalSpace Z] {A B : Set Z}
    (ha : ContractibleSpace A) (hb : ContractibleSpace B)
    (γ : ContinuousMap C (↥(A ∩ B))) :
    ∃ F : ContinuousMap S Z, MapsTo F upper A ∧ MapsTo F lower B ∧
      (∀ z : C, F (equator z) = (γ z).val) ∧
      ∀ x : ↥(upper ∩ lower), F x.val = (γ (overlapEquiv x)).val := by
  obtain ⟨F, cf, hf, hg, he, hw⟩ := extend ha hb (fun z => (γ z).val)
    γ.continuous.subtype_val (fun z => (γ z).property)
  exact ⟨⟨F, cf⟩, hf, hg, he, fun x => hw x.val x.property (longitude x) rfl⟩

section ChangeNorm
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem nonzero (e : E ≃L[ℝ] F) (x : sphere (0 : E) 1) : e x.val ≠ 0 :=
  (map_ne_zero_iff e e.injective).mpr
    (norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp x.property).trans_ne one_ne_zero))

private def changeNorm (e : E ≃L[ℝ] F) :
    ContinuousMap (sphere (0 : E) 1) (sphere (0 : F) 1) where
  toFun x := ⟨NormedSpace.normalize (e x.val), mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (nonzero e x))⟩
  continuous_toFun := by
    have h := e.continuous.comp (continuous_subtype_val (p := fun x => x ∈ sphere (0 : E) 1))
    apply continuous_induced_rng.mpr
    exact (h.norm.inv₀ fun x => norm_ne_zero_iff.mpr (nonzero e x)).smul h

private theorem changeNorm_inv (e : E ≃L[ℝ] F) :
    Function.LeftInverse (changeNorm e.symm) (changeNorm e) := by
  intro x
  apply Subtype.ext
  change NormedSpace.normalize (e.symm (‖e x.val‖⁻¹ • e x.val)) = x.val
  rw [map_smul, e.symm_apply_apply, NormedSpace.normalize_smul_of_pos
    (inv_pos.mpr (norm_pos_iff.mpr (nonzero e x))),
    NormedSpace.normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp x.property)]

end ChangeNorm

/-- A change of norm from the boundary of the solid cylinder to the
standard Euclidean two-sphere. -/
def sphereEquiv : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let e : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self,
        finrank_euclideanSpace_fin])
  { toFun := changeNorm e
    invFun := changeNorm e.symm
    left_inv := changeNorm_inv e
    right_inv := changeNorm_inv e.symm
    continuous_toFun := (changeNorm e).continuous
    continuous_invFun := (changeNorm e.symm).continuous }

end
end Quadrisecants.Belt
