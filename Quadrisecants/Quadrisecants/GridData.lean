import Quadrisecants.GridMesh
import Quadrisecants.GridBlocks
import Quadrisecants.GridIncrement

/-! Edge increments on a rectangular mesh and their behavior under refinement. -/

namespace Quadrisecants.Grid

noncomputable section
open Family Face

def data (R : Rect) (d : Base → ℂ) (n : ℕ) : Edges where
  h i j := inc (fun x => phaseOf d x (node (-R.t) R.t n j))
    (node R.l R.r n i) (node R.l R.r n (i+1))
  v i j := inc (phaseOf d (node R.l R.r n i))
    (node (-R.t) R.t n j) (node (-R.t) R.t n (j+1))

theorem inc_refine {a b : ℝ} {p : ℝ → ℂ} {n m i : ℕ} (hab : a ≤ b) (hm : 0 < m)
    (h : Edge p (node a b n i) (node a b n (i+1))) :
    ∑ k ∈ Finset.range m, inc p (node a b (n*m) (i*m+k)) (node a b (n*m) (i*m+k+1)) =
      inc p (node a b n i) (node a b n (i+1)) := by
  let x := fun k => node a b (n*m) (i*m+k)
  have hx : Monotone x := fun _ _ hkl => node_mono hab _ (Nat.add_le_add_left hkl _)
  have e₀ : x 0 = node a b n i := node_mul a b n i hm
  have e₁ : x m = node a b n (i+1) := by
    unfold x
    rw [← Nat.succ_mul, node_mul a b n (i+1) hm]
  have he : Edge p (x 0) (x m) := by rwa [e₀, e₁]
  have sum := inc_chain hx he
  rw [e₀, e₁] at sum
  exact sum

theorem reduce_h (R : Rect) (d : Base → ℂ) {n m i j : ℕ} (hm : 0 < m)
    (h : Edge (fun x => phaseOf d x (node (-R.t) R.t n j))
      (node R.l R.r n i) (node R.l R.r n (i+1))) :
    ((data R d (n*m)).reduce m).h i j = (data R d n).h i j := by
  simp only [Edges.reduce, data, node_mul _ _ n j hm]
  exact inc_refine R.lr.le hm h

theorem reduce_v (R : Rect) (d : Base → ℂ) {n m i j : ℕ} (hm : 0 < m)
    (h : Edge (phaseOf d (node R.l R.r n i))
      (node (-R.t) R.t n j) (node (-R.t) R.t n (j+1))) :
    ((data R d (n*m)).reduce m).v i j = (data R d n).v i j := by
  simp only [Edges.reduce, data, node_mul _ _ n i hm]
  exact inc_refine (neg_le_self R.ht.le) hm h

end
end Quadrisecants.Grid
