module

public import TauCeti.Topology.Algebra.Nonarchimedean.EnergyFiltration
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Order.Filter.AtTopBot.Field
public import Mathlib.Order.Filter.AtTopBot.Group
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Controlled filling

This proves the analytic part of Proposition 3.1. At the middle degree of a chain complex,
it suffices to solve the filling problem approximately on cycles, with a uniform positive
improvement in the residual. Only the group of **fillings** must be complete.
-/

open Filter Topology TauCeti

namespace WildKnot

variable {L M N : Type*} [AddCommGroup L] [AddCommGroup M] [AddCommGroup N]

/-- A map sends chains of weight at least `a` to chains of weight at least `a + s`.
A negative shift permits a loss. -/
def Shifts (F : ℝ → AddSubgroup M) (G : ℝ → AddSubgroup N)
    (f : M → N) (s : ℝ) : Prop :=
  ∀ a x, x ∈ F a → f x ∈ G (a + s)

variable {E : ℝ → AddSubgroup L} {F : ℝ → AddSubgroup M} {G : ℝ → AddSubgroup N}

theorem Shifts.continuous [TopologicalSpace M] [IsTopologicalAddGroup M]
    [TopologicalSpace N] [IsTopologicalAddGroup N]
    {f : M →+ N} {s : ℝ} (hf : Shifts F G f s)
    (hF : IsEnergyFiltration F) (hG : IsEnergyFiltration G) :
    Continuous f := by
  apply continuous_of_continuousAt_zero f
  rw [ContinuousAt, map_zero, hG.tendsto_nhds_zero_iff]
  intro a
  filter_upwards [hF.mem_nhds_zero (a - s)] with x hx
  simpa using hf (a - s) x hx

/-- Iterating a controlled approximate right inverse on cycles gives an actual filling.
This statement does not require the range of the boundary operator to be closed. -/
theorem fill_of_residual
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
    [UniformSpace N] [IsUniformAddGroup N] [CompleteSpace N]
    (hF : IsEnergyFiltration F) (hG : IsEnergyFiltration G)
    (d : N →+ M) (b : M →+ L) (H : M → N)
    (hd : Continuous d) (hsq : ∀ y, b (d y) = 0)
    {loss gain : ℝ} (hg : 0 < gain)
    (hH : Shifts F G H (-loss))
    (hres : ∀ a x, b x = 0 → x ∈ F a → x - d (H x) ∈ F (a + gain))
    {a : ℝ} {z : M} (hz : b z = 0) (ha : z ∈ F a) :
    ∃ p : N, d p = z ∧ p ∈ G (a - loss) := by
  let c (n : ℕ) := (fun x => x - d (H x))^[n] z
  have step (n : ℕ) : c (n + 1) = c n - d (H (c n)) :=
    Function.iterate_succ_apply' _ _ _
  have bound (n : ℕ) : b (c n) = 0 ∧ c n ∈ F (a + n * gain) := by
    induction n with
    | zero => simpa [c] using And.intro hz ha
    | succ n ih =>
      rw [step, map_sub, hsq, ih.1, sub_zero, Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ⟨rfl, hres _ _ ih.1 ih.2⟩
  have div : Tendsto (fun n : ℕ => a + n * gain) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const hg)
  have decay : Tendsto c atTop (𝓝 0) :=
    hF.tendsto_nhds_zero_of_mem (fun n => (bound n).2) div
  have term (n : ℕ) : H (c n) ∈ G (a + n * gain + -loss) :=
    hH _ _ (bound n).2
  have conv : Summable (fun n => H (c n)) := by
    apply hG.summable_of_mem term
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_atTop_add_const_right _ _ div
  refine ⟨∑' n, H (c n), ?_, hG.tsum_mem (fun n => ?_)⟩
  · have tel (n : ℕ) : d (∑ i ∈ Finset.range n, H (c i)) = z - c n := by
      induction n with
      | zero => simp [c]
      | succ n ih =>
        rw [Finset.sum_range_succ, map_add, ih, step]
        abel
    have lim := hd.continuousAt.tendsto.comp conv.hasSum.tendsto_sum_nat
    simp only [Function.comp_def, tel] at lim
    exact tendsto_nhds_unique lim (by simpa using (tendsto_const_nhds (x := z)).sub decay)
  · apply hG.antitone _ (term n)
    have : 0 ≤ (n : ℝ) * gain := mul_nonneg (Nat.cast_nonneg _) hg.le
    linarith

/-- A contraction for the old differential and a strictly smaller perturbation suffice.
The two boundaries `d,b` have common middle degree, with `b ∘ d = 0`.
The old boundaries are `d₀,b₀`, and the two homotopies are `H,K`. -/
theorem fill_of_perturbation
    [TopologicalSpace M] [IsTopologicalAddGroup M] [T2Space M]
    [UniformSpace N] [IsUniformAddGroup N] [CompleteSpace N]
    (hF : IsEnergyFiltration F) (hG : IsEnergyFiltration G)
    (d d₀ : N →+ M) (b b₀ : M →+ L) (H : M →+ N) (K : L →+ M)
    (hsq : ∀ y, b (d y) = 0)
    (contract : ∀ x, d₀ (H x) + K (b₀ x) = x)
    {loss gain : ℝ} (hlt : loss < gain)
    (hd : Shifts G F d 0)
    (hH : Shifts F G H (-loss)) (hK : Shifts E F K (-loss))
    (hu : Shifts G F (d₀ - d : N →+ M) gain)
    (hl : Shifts F E (b₀ - b : M →+ L) gain)
    {a : ℝ} {z : M} (hz : b z = 0) (ha : z ∈ F a) :
    ∃ p : N, d p = z ∧ p ∈ G (a - loss) := by
  apply fill_of_residual hF hG d b H (hd.continuous hG hF) hsq
    (sub_pos.mpr hlt) hH _ hz ha
  intro v x bx hx
  have e₁ := hu _ _ (hH v x hx)
  have e₂ := hK _ _ (hl v x hx)
  rw [show v + -loss + gain = v + (gain - loss) by linarith] at e₁
  rw [show v + gain + -loss = v + (gain - loss) by linarith] at e₂
  have eq : x - d (H x) = (d₀ - d) (H x) + K ((b₀ - b) x) := by
    simp only [AddMonoidHom.sub_apply, bx, sub_zero]
    conv_lhs => lhs; rw [← contract x]
    abel
  rw [eq]
  exact add_mem e₁ e₂

end WildKnot
