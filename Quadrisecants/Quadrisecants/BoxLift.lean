import Quadrisecants.FacePath
import Mathlib.Tactic.Linarith

/-! Compare argument increments on opposite pairs of sides of a rectangle. -/

namespace Quadrisecants.Face

open Set

/-- The bottom, top, left and right sides have continuous arguments which
agree as real numbers at their common corners. -/
def BoundaryLift (P : ℝ → ℝ → ℂ) (a b u v : ℝ) : Prop :=
  ∃ B T L R : ℝ → ℝ,
    ContinuousOn B (Icc a b) ∧ ContinuousOn T (Icc a b) ∧
    ContinuousOn L (Icc u v) ∧ ContinuousOn R (Icc u v) ∧
    (∀ x ∈ Icc a b, Complex.exp (B x * Complex.I) = P x u) ∧
    (∀ x ∈ Icc a b, Complex.exp (T x * Complex.I) = P x v) ∧
    (∀ t ∈ Icc u v, Complex.exp (L t * Complex.I) = P a t) ∧
    (∀ t ∈ Icc u v, Complex.exp (R t * Complex.I) = P b t) ∧
    B a = L u ∧ B b = R u ∧ T a = L v ∧ T b = R v

variable {P : ℝ → ℝ → ℂ} {a b u v : ℝ} {f g : ℝ → ℝ}

private lemma exp_diff (x y : ℝ) :
    Complex.exp (((x-y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (x * Complex.I) / Complex.exp (y * Complex.I) := by
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem BoundaryLift.increment (h : BoundaryLift P a b u v) (hab : a ≤ b) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc a b))
    (ef : ∀ x ∈ Icc a b, Complex.exp (f x * Complex.I) = P x u / P x v)
    (hg : ContinuousOn g (Icc u v))
    (eg : ∀ t ∈ Icc u v, Complex.exp (g t * Complex.I) = (P b t / P a t) / (P b u / P a u)) :
    f a - f b = g v - g u := by
  obtain ⟨B,T,L,R,hB,hT,hL,hR,eB,eT,eL,eR,ba,bb,ta,tb⟩ := h
  have hu := left_mem_Icc.mpr huv
  have horiz : f a - (B a - T a) = f b - (B b - T b) := by
    refine path_unique isPreconnected_Icc hf (hB.sub hT) ?_
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)
    intro x hx
    change Complex.exp (f x * Complex.I) = Complex.exp (((B x - T x : ℝ) : ℂ) * Complex.I)
    rw [ef x hx,exp_diff,eB x hx,eT x hx]
  have vert : g u - (R u - L u - (R u - L u)) = g v - (R v - L v - (R u - L u)) := by
    refine path_unique isPreconnected_Icc hg
      ((hR.sub hL).sub (continuousOn_const (c := R u - L u))) ?_
      u hu v (right_mem_Icc.mpr huv)
    intro t ht
    change Complex.exp (g t * Complex.I) =
      Complex.exp (((R t - L t - (R u - L u) : ℝ) : ℂ) * Complex.I)
    rw [eg t ht,exp_diff,exp_diff,exp_diff,eR t ht,eL t ht,eR u hu,eL u hu]
  rw [ba,bb,ta,tb] at horiz
  linarith

theorem BoundaryLift.eq_ends (h : BoundaryLift P a b u v) (hab : a ≤ b) (huv : u ≤ v)
    (hf : ContinuousOn f (Icc a b))
    (ef : ∀ x ∈ Icc a b, Complex.exp (f x * Complex.I) = P x u / P x v)
    (he : P a = P b) : f a = f b := by
  have hn (t) (ht : t ∈ Icc u v) : P a t ≠ 0 := by
    obtain ⟨_,_,L,_,_,_,_,_,_,_,eL,_⟩ := h
    rw [← eL t ht]
    exact Complex.exp_ne_zero _
  apply sub_eq_zero.mp
  refine (h.increment hab huv hf ef (g := fun _ => 0) continuousOn_const ?_).trans (sub_self _)
  intro t ht
  rw [← he,div_self (hn t ht),div_self (hn u (left_mem_Icc.mpr huv))]
  simp

end Quadrisecants.Face
