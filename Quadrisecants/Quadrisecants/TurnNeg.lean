import Quadrisecants.ArgumentChange

/-! Negating a phase preserves the change of argument around a rectangle. -/

namespace Quadrisecants.Face

open Set

variable {p q : ℝ → ℂ} {a b u v : ℝ}

theorem Edge.change_neg (h : Edge p a b) (ab : a ≤ b) :
    changeArg (fun x ↦ -p x) a b = changeArg p a b := by
  obtain ⟨f, hf⟩ := h.lift
  have hn : Lifts (fun x ↦ -p x) a b (fun x ↦ f x + Real.pi) := by
    refine ⟨hf.1.add continuousOn_const, ?_⟩
    intro x hx
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I,
      hf.2 x hx, mul_neg_one]
  rw [hn.change ab, hf.change ab, add_sub_add_right_eq_sub]

theorem Edge.change_congr (h : Edge p a b) (ab : a ≤ b)
    (eq : ∀ x ∈ Icc a b, p x = q x) :
    changeArg p a b = changeArg q a b := by
  obtain ⟨f, hf⟩ := h.lift
  have hq : Lifts q a b f := ⟨hf.1, fun x hx ↦ (hf.2 x hx).trans (eq x hx)⟩
  exact (hf.change ab).trans (hq.change ab).symm

variable {P Q : ℝ → ℝ → ℂ}

theorem turn_neg (ab : a ≤ b) (uv : u ≤ v)
    (hB : Edge (fun x ↦ P x u) a b) (hT : Edge (fun x ↦ P x v) a b)
    (hL : Edge (P a) u v) (hR : Edge (P b) u v) :
    turn (fun x t ↦ -P x t) a b u v = turn P a b u v := by
  unfold turn
  rw [hB.change_neg ab, hR.change_neg uv, hT.change_neg ab, hL.change_neg uv]

theorem turn_congr (ab : a ≤ b) (uv : u ≤ v)
    (hB : Edge (fun x ↦ P x u) a b) (hT : Edge (fun x ↦ P x v) a b)
    (hL : Edge (P a) u v) (hR : Edge (P b) u v)
    (eq : ∀ x ∈ Icc a b, ∀ t ∈ Icc u v, P x t = Q x t) :
    turn P a b u v = turn Q a b u v := by
  unfold turn
  rw [hB.change_congr (q := fun x ↦ Q x u) ab (fun x hx ↦ eq x hx u (left_mem_Icc.mpr uv)),
    hR.change_congr uv (eq b (right_mem_Icc.mpr ab)),
    hT.change_congr (q := fun x ↦ Q x v) ab (fun x hx ↦ eq x hx v (right_mem_Icc.mpr uv)),
    hL.change_congr uv (eq a (left_mem_Icc.mpr ab))]

end Quadrisecants.Face
