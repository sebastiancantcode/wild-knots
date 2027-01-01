import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Increasing coordinates for two branches

One function compresses all positive times simultaneously. The compact
minimum uses every pair of parameters, even pairs in different directions.
There is no assumption that the matched times form an interval or a graph.
-/

namespace Quadrisecants.Scale

open Set

variable {E : Type*} [NormedAddCommGroup E]

theorem asymmetric {B : ℝ} {γ : ℝ → E} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ StrictMono θ ∧
      ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B, 0 < s → t < 0 →
        ‖γ s‖ ≤ ‖γ t‖ → |θ s| < |θ t| := by
  have hmem : (0:ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
  let _ : Nonempty ↥(Icc (-B) B) := ⟨⟨0,hmem⟩⟩
  let r := fun u : ↥(Icc (-B) B) => ‖γ u‖
  have cr : Continuous r := (continuousOn_iff_continuous_domRestrict.mp hc).norm
  let cost := fun (x : ℝ) (p : ↥(Icc (-B) B) × ↥(Icc (-B) B)) =>
    |(p.2 : ℝ)| + max 0 (x - (p.1 : ℝ)) + max 0 (r p.1 - r p.2)
  have cc : Continuous (Function.uncurry cost) := by
    unfold Function.uncurry cost
    exact continuous_snd.snd.subtype_val.abs.add
      (continuous_const.max (continuous_fst.sub continuous_snd.fst.subtype_val)) |>.add
      (continuous_const.max ((cr.comp continuous_snd.fst).sub (cr.comp continuous_snd.snd)))
  let D := fun x => sInf (cost x '' univ)
  have cd : Continuous D := isCompact_univ.continuous_sInf (f := cost) cc
  have kc (x : ℝ) : IsCompact (cost x '' univ) :=
    isCompact_univ.image (cc.comp (continuous_const.prodMk continuous_id))
  have attain (x : ℝ) : ∃ p, cost x p = D x := by
    obtain ⟨p,_,h⟩ := (kc x).sInf_mem (univ_nonempty.image _)
    exact ⟨p,h⟩
  have le (x : ℝ) (p : ↥(Icc (-B) B) × ↥(Icc (-B) B)) : D x ≤ cost x p :=
    csInf_le (kc x).bddBelow (mem_image_of_mem _ (mem_univ p))
  have md : Monotone D := by
    intro x y hxy
    obtain ⟨p,hp⟩ := attain y
    rw [← hp]
    exact (le x p).trans (add_le_add (add_le_add le_rfl
      (max_le_max le_rfl (sub_le_sub hxy le_rfl))) le_rfl)
  have pd (x : ℝ) (hx : 0 < x) : 0 < D x := by
    obtain ⟨⟨u,v⟩,hp⟩ := attain x
    rw [← hp]
    change 0 < |(v:ℝ)| + max 0 (x - u) + max 0 (r u - r v)
    have h₁ := le_max_left (0:ℝ) (x - u)
    have h₂ := le_max_left (0:ℝ) (r u - r v)
    by_cases hv : (v:ℝ) = 0
    · have hr : r v = 0 := by simp [r,hv,h0]
      by_cases hu : (u:ℝ) = 0
      · have hpos : 0 < max 0 (x - u) := by simpa [hu] using hx
        exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (abs_nonneg _) hpos) h₂
      · have hune : γ u ≠ 0 := (hi.ne u.property hmem hu).trans_eq h0
        have hpos : 0 < max 0 (r u - r v) :=
          lt_of_lt_of_le (by rw [hr,sub_zero]; exact norm_pos_iff.mpr hune) (le_max_right _ _)
        exact add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) h₁) hpos
    · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (abs_pos.mpr hv) h₁) h₂
  let θ := fun x => if x ≤ 0 then (B+1)*x else x*D x
  have cz : θ 0 = 0 := by simp [θ]
  have hθ : StrictMono θ := by
    have hbp : 0 < B + 1 := by linarith
    intro x y hxy
    unfold θ
    by_cases hy : y ≤ 0
    · rw [ite_eq_left hy,ite_eq_left (hxy.le.trans hy)]
      exact mul_lt_mul_of_pos_left hxy hbp
    have hy' := lt_of_not_ge hy
    rw [ite_eq_right hy]
    by_cases hx : x ≤ 0
    · rw [ite_eq_left hx]
      exact (mul_nonpos_of_nonneg_of_nonpos hbp.le hx).trans_lt (mul_pos hy' (pd _ hy'))
    rw [ite_eq_right hx]
    exact (mul_le_mul_of_nonneg_left (md hxy.le) (lt_of_not_ge hx).le).trans_lt
      (mul_lt_mul_of_pos_right hxy (pd _ hy'))
  have ct : Continuous θ :=
    Continuous.if_le (continuous_const.mul continuous_id) (continuous_id.mul cd)
      continuous_id continuous_const (fun t ht => by change t = 0 at ht; simp [ht])
  refine ⟨θ,ct,cz,hθ,?_⟩
  intro s hs t ht hsp htn hr
  have hd : D s ≤ |t| := by
    have hh := le s (⟨s,hs⟩,⟨t,ht⟩)
    simpa [cost,r,max_eq_left (sub_nonpos.mpr hr)] using hh
  have hp : 0 < θ s := cz ▸ hθ hsp
  have hn : θ t < 0 := cz ▸ hθ htn
  rw [abs_of_pos hp,abs_of_neg hn]
  unfold θ
  rw [ite_eq_left htn.le,ite_eq_right (not_le.mpr hsp),← mul_neg,← abs_of_neg htn]
  exact (mul_le_mul_of_nonneg_left hd hsp.le).trans_lt
    (mul_lt_mul_of_pos_right (hs.2.trans_lt (lt_add_one _)) (abs_pos.mpr htn.ne))

end Quadrisecants.Scale

