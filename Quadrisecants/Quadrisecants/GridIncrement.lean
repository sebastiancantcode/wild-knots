import Quadrisecants.ArgumentChange
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Integer increments on grid edges

Subtract the difference of the principal endpoint arguments from the
continuous change of argument. The resulting integer number of turns is
additive under subdivision. A small perturbation contributes only the
difference of two vertex corrections.
-/

namespace Quadrisecants.Grid

noncomputable section
open Set Real Face
open scoped Classical

private def fullTurns (t : ℝ) : ℤ :=
  if h : Circle.exp t = 1 then (Circle.exp_eq_one.mp h).choose else 0

private theorem fullTurns_eq {t : ℝ} (ht : Circle.exp t = 1) :
    (fullTurns t : ℝ) * (2 * π) = t := by
  rw [fullTurns, dite_eq_left ht]
  exact (Circle.exp_eq_one.mp ht).choose_spec.symm

private theorem turns_inj {m n : ℤ} (h : (m : ℝ) * (2 * π) = (n : ℝ) * (2 * π)) :
    m = n :=
  Int.cast_injective (α := ℝ) (mul_right_cancel₀ two_pi_pos.ne' h)

private theorem exp_principal {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (z.arg * Complex.I) = z := by
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

private theorem exp_adjust {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    {t : ℝ} (ht : Complex.exp (t * Complex.I) = p) :
    Complex.exp (((t + (q / p).arg : ℝ) : ℂ) * Complex.I) = q := by
  have he : ‖q / p‖ = 1 := by rw [norm_div, hq, hp, div_one]
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, ht, exp_principal he, mul_comm]
  exact div_mul_cancel₀ _ (norm_ne_zero_iff.mp (hp.trans_ne one_ne_zero))

/-- Signed number of turns after the principal endpoint contribution is removed. -/
def inc (p : ℝ → ℂ) (a b : ℝ) : ℤ :=
  fullTurns (changeArg p a b - ((p b).arg - (p a).arg))

/-- Integer correction at a vertex whose phase changes from `p` to `q`. -/
def adj (p q : ℂ) : ℤ := fullTurns (p.arg + (q / p).arg - q.arg)

theorem adj_eq {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (adj p q : ℝ) * (2 * π) = p.arg + (q / p).arg - q.arg := by
  apply fullTurns_eq
  have e : Circle.exp (p.arg + (q / p).arg) = Circle.exp q.arg := by
    apply Subtype.ext
    exact (exp_adjust hp hq (exp_principal hp)).trans (exp_principal hq).symm
  rw [Circle.exp_sub, e, div_self']

variable {p q : ℝ → ℂ} {a b c : ℝ}

theorem inc_eq (ab : a ≤ b) (hp : Edge p a b) :
    (inc p a b : ℝ) * (2 * π) = changeArg p a b - ((p b).arg - (p a).arg) := by
  apply fullTurns_eq
  obtain ⟨f, hf, ha⟩ := hp.attach ab (p a).arg (exp_principal (hp.2 _ (left_mem_Icc.mpr ab)))
  have hb := right_mem_Icc.mpr ab
  have e : Circle.exp (f b) = Circle.exp (p b).arg := by
    apply Subtype.ext
    exact (hf.2 b hb).trans (exp_principal (hp.2 _ hb)).symm
  rw [hf.change ab, ha, sub_sub_sub_cancel_right, Circle.exp_sub, e, div_self']

theorem changeArg_perturb (ab : a ≤ b) (hp : Edge p a b) (hq : Edge q a b)
    (close : ∀ x ∈ Icc a b, dist (q x) (p x) < 1) :
    changeArg q a b = changeArg p a b + ((q b / p b).arg - (q a / p a).arg) := by
  have hn (x : ℝ) (hx : x ∈ Icc a b) : p x ≠ 0 :=
    norm_ne_zero_iff.mp ((hp.2 x hx).trans_ne one_ne_zero)
  have hm : MapsTo (fun x => q x / p x) (Icc a b) Complex.slitPlane := by
    intro x hx
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖q x / p x - 1‖ < 1
    rw [div_sub_one (hn x hx), norm_div, hp.2 x hx, div_one, ← dist_eq_norm]
    exact close x hx
  obtain ⟨f, hf⟩ := hp.lift
  have hg : Lifts q a b (fun x => f x + (q x / p x).arg) :=
    ⟨hf.1.add (Complex.continuousOn_arg.comp (hq.1.div hp.1 hn) hm),
      fun x hx => exp_adjust (hp.2 _ hx) (hq.2 _ hx) (hf.2 _ hx)⟩
  rw [hg.change ab, hf.change ab]
  ring

theorem inc_perturb (ab : a ≤ b) (hp : Edge p a b) (hq : Edge q a b)
    (close : ∀ x ∈ Icc a b, dist (q x) (p x) < 1) :
    inc q a b = inc p a b + (adj (p b) (q b) - adj (p a) (q a)) := by
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  apply turns_inj
  rw [Int.cast_add, Int.cast_sub, add_mul, sub_mul, inc_eq ab hq, inc_eq ab hp,
    adj_eq (hp.2 _ hb) (hq.2 _ hb), adj_eq (hp.2 _ ha) (hq.2 _ ha),
    changeArg_perturb ab hp hq close]
  ring

theorem inc_add (hc : c ∈ Icc a b) (hp : Edge p a b) :
    inc p a c + inc p c b = inc p a b := by
  have sub {u v : ℝ} (h : Icc u v ⊆ Icc a b) : Edge p u v :=
    ⟨hp.1.mono h, fun x hx => hp.2 x (h hx)⟩
  apply turns_inj
  rw [Int.cast_add, add_mul, inc_eq hc.1 (sub (Icc_subset_Icc_right hc.2)),
    inc_eq hc.2 (sub (Icc_subset_Icc_left hc.1)), inc_eq (hc.1.trans hc.2) hp, hp.add hc]
  ring

theorem inc_chain {n : ℕ} {x : ℕ → ℝ} (hx : Monotone x) (hp : Edge p (x 0) (x n)) :
    ∑ i ∈ Finset.range n, inc p (x i) (x (i+1)) = inc p (x 0) (x n) := by
  induction n with
  | zero =>
    have h := inc_add (c := x 0) ⟨le_rfl, le_rfl⟩ hp
    simpa using (add_left_cancel (h.trans (add_zero _).symm)).symm
  | succ n ih =>
    have hn := hx (Nat.le_succ n)
    have hs : Icc (x 0) (x n) ⊆ Icc (x 0) (x (n+1)) := Icc_subset_Icc_right hn
    rw [Finset.sum_range_succ, ih ⟨hp.1.mono hs, fun t ht => hp.2 t (hs ht)⟩,
      inc_add ⟨hx (Nat.zero_le n), hn⟩ hp]

end
end Quadrisecants.Grid
