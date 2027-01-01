import Mathlib.Basic.Real.Basic

/-!
# Combinatorics of two neighboring rows

A path in the index rectangle joins the two sorted lists of subdivision
points. A step advances one endpoint of a transverse edge, sweeping out
one triangle. No divisibility condition relates the row lengths.
-/
namespace Quadrisecants.Zipper

structure Path (m n : ℕ) where
  a : ℕ → ℕ
  b : ℕ → ℕ
  a0 : a 0 = 0
  b0 : b 0 = 0
  alast : a (m+n) = m
  blast : b (m+n) = n
  step : ∀ k, k < m+n →
    (a (k+1) = a k+1 ∧ b (k+1) = b k) ∨ (a (k+1) = a k ∧ b (k+1) = b k+1)
  bound : ∀ k, k ≤ m+n → a k ≤ m ∧ b k ≤ n
  close : ∀ k, k ≤ m+n →
    |(a k : ℝ)/m - (b k : ℝ)/n| ≤ max (1/(m : ℝ)) (1/(n : ℝ))

abbrev Node := ℕ × ℕ
abbrev Face (w : ℕ → ℕ) := {q : ℕ × ℕ // q.2 < w q.1 + w (q.1+1)}
abbrev Rows (w : ℕ → ℕ) := ∀ i, Path (w i) (w (i+1))

def wall (i j : ℕ) : Set Node := {(i,j), (i,j+1)}

variable {w : ℕ → ℕ} (Z : Rows w)

def rung (i k : ℕ) : Set Node := {(i,(Z i).a k), (i+1,(Z i).b k)}

def face (q : Face w) : Set Node := rung Z q.val.1 q.val.2 ∪ rung Z q.val.1 (q.val.2+1)

end Quadrisecants.Zipper
