import Quadrisecants.GridDiagram
import Quadrisecants.GridMarks

/-! A zero on a shared closed edge forces equal marks on its two cells. -/

namespace Quadrisecants.Grid
open Set Family
noncomputable section

abbrev x (R : Rect) := node R.l R.r
abbrev t (R : Rect) := node (-R.t) R.t

variable {n i j : ℕ}

theorem horizontal (R : Rect) (hi : i < n) (hj : j ≤ n) :
    MapsTo (fun s => (s,t R n j)) (span R.l R.r n i) R.base :=
  fun _ hs => ⟨span_sub R.lr.le hi hs,node_mem (neg_le_self R.ht.le) (Nat.zero_lt_of_lt hi) hj⟩

theorem vertical (R : Rect) (hi : i ≤ n) (hj : j < n) :
    MapsTo (fun s => (x R n i,s)) (span (-R.t) R.t n j) R.base :=
  fun _ hs => ⟨node_mem R.lr.le (Nat.zero_lt_of_lt hj) hi,span_sub (neg_le_self R.ht.le) hj hs⟩

namespace Diagram
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (D : Diagram f) {y : Y} {c : X → ℤ} {w : Field}

theorem horizontal_ne (h : Marks f D.p D.R y c n w)
    (hi : i < n) (hj : exposed n (w i) j) :
    ∀ s ∈ span D.R.l D.R.r n i, D.d y (s,t D.R n j) ≠ 0 := by
  intro s hs he
  have hi' := horizontal D.R hi hj.le hs
  have hin := D.inside y _ hi' he
  rw [Rect.interior_base] at hin
  obtain ⟨a,ha,pa⟩ := D.hit _ _ hi' he
  exact hj.conflict (neg_le_self D.R.ht.le) (Nat.zero_lt_of_lt hi) hin.2 (c a)
    (fun k hk hmem => h i hi k hk a ha (pa.symm ▸ (show (s,t D.R n j) ∈ cell D.R n i k
      from ⟨hs,hmem⟩)))

theorem vertical_ne (h : Marks f D.p D.R y c n w)
    (hi : exposed n (fun k => w k j) i) (hj : j < n) :
    ∀ s ∈ span (-D.R.t) D.R.t n j, D.d y (x D.R n i,s) ≠ 0 := by
  intro s hs he
  have hi' := vertical D.R hi.le hj hs
  have hin := D.inside y _ hi' he
  rw [Rect.interior_base] at hin
  obtain ⟨a,ha,pa⟩ := D.hit _ _ hi' he
  exact hi.conflict D.R.lr.le (Nat.zero_lt_of_lt hj) hin.1 (c a)
    (fun k hk hmem => h k hk j hj a ha (pa.symm ▸ (show (x D.R n i,s) ∈ cell D.R n k j
      from ⟨hmem,hs⟩)))

end Diagram
end
end Quadrisecants.Grid
