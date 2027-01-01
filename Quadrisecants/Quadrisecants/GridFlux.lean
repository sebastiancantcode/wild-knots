import Quadrisecants.ArgumentChange

/-!
# Cancellation on a square grid

The edges carry arbitrary integers. An internal edge separating cells of
equal weight drops out of the weighted sum of boundary circulations.
Changing edge data by vertex differences has no effect on any cell.
-/

namespace Quadrisecants.Grid

open Finset

abbrev Field := ℕ → ℕ → ℤ

structure Edges where
  h : Field
  v : Field

def Edges.curl (e : Edges) (i j : ℕ) : ℤ :=
  (e.v (i+1) j - e.v i j) - (e.h i (j+1) - e.h i j)

def pair (n : ℕ) (w f : Field) : ℤ :=
  ∑ i ∈ range n, ∑ j ∈ range n, w i j * f i j

theorem telescope (n : ℕ) (w f : ℕ → ℤ)
    (ha : f 0 = 0) (hb : f n = 0)
    (h : ∀ i, i+1 < n → w i ≠ w (i+1) → f (i+1) = 0) :
    ∑ i ∈ range n, w i * (f (i+1) - f i) = 0 := by
  have same (i : ℕ) (hi : i ∈ range n) :
      w i * (f (i+1) - f i) = w (i+1) * f (i+1) - w i * f i := by
    rw [mul_sub]
    by_cases hw : w i = w (i+1)
    · rw [hw]
    have he : f (i+1) = 0 := by
      rcases (show i+1 ≤ n from mem_range.mp hi).eq_or_lt with hi' | hi'
      · exact hi'.symm ▸ hb
      · exact h i hi' hw
    rw [he, mul_zero, mul_zero]
  rw [sum_congr rfl same, sum_range_sub (fun i => w i * f i), ha, hb, mul_zero, mul_zero, sub_self]

def exposed (n : ℕ) (w : ℕ → ℤ) (k : ℕ) : Prop :=
  k = 0 ∨ k = n ∨ ∃ i, k = i+1 ∧ k < n ∧ w i ≠ w (i+1)

theorem cancel {n : ℕ} {w : Field} (e : Edges)
    (hh : ∀ i, i < n → ∀ j, exposed n (w i) j → e.h i j = 0)
    (hv : ∀ j, j < n → ∀ i, exposed n (fun k => w k j) i → e.v i j = 0) :
    pair n w e.curl = 0 := by
  unfold pair Edges.curl
  simp only [mul_sub (w _ _) (_ - _) (_ - _), sum_sub_distrib]
  rw [sum_comm (f := fun i j => w i j * (e.v (i+1) j - e.v i j))]
  have H (i) (hi : i ∈ range n) := hh i (mem_range.mp hi)
  have V (j) (hj : j ∈ range n) := hv j (mem_range.mp hj)
  rw [sum_eq_zero (fun j hj => telescope n (fun i => w i j) (fun i => e.v i j)
    (V j hj 0 (.inl rfl)) (V j hj n (.inr (.inl rfl)))
    (fun i hi hw => V j hj _ (.inr (.inr ⟨i,rfl,hi,hw⟩)))),
    sum_eq_zero (fun i hi => telescope n (w i) (e.h i)
    (H i hi 0 (.inl rfl)) (H i hi n (.inr (.inl rfl)))
    (fun j hj hw => H i hi _ (.inr (.inr ⟨j,rfl,hj,hw⟩)))), sub_self]

theorem compare {n : ℕ} {w : Field} (e f : Edges) (a : Field)
    (hh : ∀ i, i < n → ∀ j, exposed n (w i) j →
      f.h i j = e.h i j + (a (i+1) j - a i j))
    (hv : ∀ j, j < n → ∀ i, exposed n (fun k => w k j) i →
      f.v i j = e.v i j + (a i (j+1) - a i j)) :
    pair n w f.curl = pair n w e.curl := by
  let g : Edges := ⟨fun i j => f.h i j - (e.h i j + (a (i+1) j - a i j)),
                     fun i j => f.v i j - (e.v i j + (a i (j+1) - a i j))⟩
  have hg : pair n w g.curl = 0 := cancel g
    (fun i hi j hj => sub_eq_zero.mpr (hh i hi j hj))
    (fun j hj i hi => sub_eq_zero.mpr (hv j hj i hi))
  have eq : g.curl = fun i j => f.curl i j - e.curl i j := by
    funext i j
    simp only [Edges.curl, g]
    ring
  rw [eq] at hg
  simp only [pair, mul_sub (w _ _) (f.curl _ _) (e.curl _ _), sum_sub_distrib] at hg
  exact sub_eq_zero.mp hg

end Quadrisecants.Grid
