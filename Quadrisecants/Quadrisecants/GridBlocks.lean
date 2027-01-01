import Quadrisecants.GridFlux

/-! Summing the four boundary increments of each block after uniform refinement. -/

namespace Quadrisecants.Grid
open Finset

def Edges.reduce (e : Edges) (m : ℕ) : Edges where
  h i j := ∑ a ∈ range m, e.h (i*m+a) (j*m)
  v i j := ∑ b ∈ range m, e.v (i*m) (j*m+b)

theorem Edges.reduce_curl (e : Edges) (m i j : ℕ) :
    (e.reduce m).curl i j =
      ∑ a ∈ range m, ∑ b ∈ range m, e.curl (i*m+a) (j*m+b) := by
  have split (p q : ℕ → ℕ → ℤ) :
      ∑ a ∈ range m, ∑ b ∈ range m, (p a b - q a b) =
      (∑ a ∈ range m, ∑ b ∈ range m, p a b) - ∑ a ∈ range m, ∑ b ∈ range m, q a b := by
    simp only [sum_sub_distrib]
  unfold curl
  rw [split (fun a b => e.v (i*m+a+1) (j*m+b) - e.v (i*m+a) (j*m+b))
    (fun a b => e.h (i*m+a) (j*m+b+1) - e.h (i*m+a) (j*m+b))]
  rw [sum_comm (f := fun a b => e.v (i*m+a+1) (j*m+b) - e.v (i*m+a) (j*m+b))]
  have vertical (b : ℕ) :
      ∑ a ∈ range m, (e.v (i*m+a+1) (j*m+b) - e.v (i*m+a) (j*m+b)) =
        e.v (i*m+m) (j*m+b) - e.v (i*m) (j*m+b) := by
    simpa only [Nat.add_assoc, Nat.add_zero] using
      sum_range_sub (fun a => e.v (i*m+a) (j*m+b)) m
  have horizontal (a : ℕ) :
      ∑ b ∈ range m, (e.h (i*m+a) (j*m+b+1) - e.h (i*m+a) (j*m+b)) =
        e.h (i*m+a) (j*m+m) - e.h (i*m+a) (j*m) := by
    simpa only [Nat.add_assoc, Nat.add_zero] using
      sum_range_sub (fun b => e.h (i*m+a) (j*m+b)) m
  simp only [vertical, horizontal, sum_sub_distrib, reduce, Nat.succ_mul]

theorem blocks (n m : ℕ) (f : ℕ → ℤ) :
    ∑ i ∈ range (n*m), f i = ∑ i ∈ range n, ∑ a ∈ range m, f (i*m+a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem pair_reduce (n m : ℕ) (e : Edges) (w t : Field)
    (h : ∀ i, i < n → ∀ j, j < n → ∀ a, a < m → ∀ b, b < m →
       e.curl (i*m+a) (j*m+b) ≠ 0 → t (i*m+a) (j*m+b) = w i j) :
    pair (n*m) t e.curl = pair n w (e.reduce m).curl := by
  unfold pair
  rw [blocks n m]
  refine sum_congr rfl fun i hi => ?_
  simp_rw [blocks n m]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [e.reduce_curl, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b hb => ?_
  by_cases he : e.curl (i*m+a) (j*m+b) = 0
  · rw [he, mul_zero, mul_zero]
  rw [h i (mem_range.mp hi) j (mem_range.mp hj) a (mem_range.mp ha) b (mem_range.mp hb) he]

end Quadrisecants.Grid
