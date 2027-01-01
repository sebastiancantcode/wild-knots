import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Linarith

/-!
# Three independent linear heights separating two compact families

Perturb the given height by the same small multiple of each coordinate
in a fixed basis. Besides zero, at most one parameter makes these three
forms dependent. Compactness allows a single positive margin on both
caps, simultaneously for all three perturbed heights.
-/

namespace Quadrisecants.ConeFaces
open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def perturb (e : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (h : E →ₗ[ℝ] ℝ) (t : ℝ) :
    E →ₗ[ℝ] (Fin 3 → ℝ) :=
  LinearMap.pi (fun _ : Fin 3 => h) + t • e.toLinearMap

theorem perturb_apply (e : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (h : E →ₗ[ℝ] ℝ) (t : ℝ)
    (x : E) (i : Fin 3) : perturb e h t x i = h x + t * e x i := rfl

theorem perturb_injective (e : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (h : E →ₗ[ℝ] ℝ) {t : ℝ}
    (ht : 0 < t) (good : h (e.symm 1) + t ≠ 0) : Function.Injective (perturb e h t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have eq : h x • e.symm 1 + t • x = 0 := by
    apply e.injective
    rw [map_add, map_smul, map_smul, e.apply_symm_apply, map_zero]
    funext i
    change h x * 1 + t * e x i = 0
    rw [mul_one]
    exact congrFun hx i
  have hzero : (h (e.symm 1) + t) * h x = 0 := by
    have m := congrArg h eq
    rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at m
    rw [add_mul, mul_comm (h (e.symm 1))]
    exact m
  rw [(mul_eq_zero.mp hzero).resolve_left good, zero_smul, zero_add] at eq
  exact (smul_eq_zero.mp eq).resolve_left ht.ne'

private theorem choose_parameter {O : Set ℝ} (op : IsOpen O) (zero : (0 : ℝ) ∈ O) (b : ℝ) :
    ∃ t ∈ O, 0 < t ∧ b + t ≠ 0 := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp op 0 zero
  have mem {t : ℝ} (ht : 0 < t) (lt : t < r) : t ∈ O := by
    apply sub
    rwa [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht]
  by_cases e : b + r / 2 = 0
  · exact ⟨r / 3, mem (by linarith) (by linarith), by linarith, by linarith⟩
  · exact ⟨r / 2, mem (by linarith) (by linarith), by linarith, e⟩

variable [FiniteDimensional ℝ E] {D : Type*} [TopologicalSpace D] [CompactSpace D]

theorem heights (hd : Module.finrank ℝ E = 3) (h : E →ₗ[ℝ] ℝ)
    {l u : D → E} (cl : Continuous l) (cu : Continuous u)
    (lo : ∀ v, h (l v) < 0) (hi : ∀ v, 0 < h (u v)) :
    ∃ (z : E ≃ₗ[ℝ] (Fin 3 → ℝ)) (t : ℝ), 0 < t ∧
      ∀ i v, z (l v) i < -t ∧ t < z (u v) i := by
  have dim : Module.finrank ℝ E = Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [hd, Module.finrank_pi, Fintype.card_fin]
  let e : E ≃ₗ[ℝ] (Fin 3 → ℝ) := LinearEquiv.ofFinrankEq _ _ dim
  let A := ⋂ i : Fin 3, {p : ℝ × D |
    perturb e h p.1 (l p.2) i < -p.1 ∧ p.1 < perturb e h p.1 (u p.2) i}
  have op : IsOpen A := by
    apply isOpen_iInter_of_finite
    intro i
    have cont {f : D → E} (cf : Continuous f) :
        Continuous (fun p : ℝ × D => perturb e h p.1 (f p.2) i) := by
      have c := cf.comp (continuous_snd : Continuous (Prod.snd : ℝ × D → D))
      exact (h.continuous_of_finiteDimensional.comp c).add
        (continuous_fst.mul ((continuous_apply i).comp
          (e.toLinearMap.continuous_of_finiteDimensional.comp c)))
    exact (isOpen_lt (cont cl) continuous_fst.neg).inter (isOpen_lt continuous_fst (cont cu))
  have init : ({0} : Set ℝ) ×ˢ (univ : Set D) ⊆ A := by
    rintro ⟨t,v⟩ ⟨(rfl : t = 0), _⟩
    refine mem_iInter.mpr fun i => ?_
    simp only [mem_ofPred_eq, perturb_apply, zero_mul, add_zero, neg_zero]
    exact ⟨lo v, hi v⟩
  obtain ⟨O, V, hO, _, h0, hv, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ op init
  obtain ⟨t, ht, hp, good⟩ := choose_parameter hO (h0 (mem_singleton _)) (h (e.symm 1))
  refine ⟨LinearEquiv.ofInjectiveOfFinrankEq (perturb e h t)
    (perturb_injective e h hp good) dim, t, hp, fun i v => ?_⟩
  have ha : (t,v) ∈ A := hsub ⟨ht, hv (mem_univ v)⟩
  exact mem_iInter.mp ha i

end
end Quadrisecants.ConeFaces
