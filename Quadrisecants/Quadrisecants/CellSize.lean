import Quadrisecants.Spacing
import Quadrisecants.Triangle
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Size and location of triangular cells in the half-strip

The product metric measures the larger coordinate difference. Across a
rung the longitudinal difference is the grid step and the transverse
difference is controlled by the row path. Along a wall the only change
is one subdivision of the corresponding row.
-/

noncomputable section
namespace Quadrisecants.Zipper

open Set

abbrev Plane := ℝ × ℝ

def band (n : ℕ) : Set Plane := Icc (n : ℝ) ((n : ℝ) + 1) ×ˢ Icc 0 1

variable {δ : ℕ → ℝ} (G : Spacing.Grid δ) (Z : Rows G.w)

def pos (x : Node) : Plane := (G.s x.1, (x.2 : ℝ) / G.w x.1)

def cell (q : Face G.w) : Set Plane := convexHull ℝ (pos G '' face Z q)

theorem vertex (q : Face G.w) (i : Node) (hi : i ∈ face Z q) :
    pos G i ∈ cell G Z q :=
  subset_convexHull ℝ _ (mem_image_of_mem _ hi)

private theorem row_height {i j : ℕ} (hj : j ≤ G.w i) :
    (pos G (i,j)).2 ∈ Icc (0 : ℝ) 1 := by
  have hp : 0 < (G.w i : ℝ) := Nat.cast_pos.mpr (G.pos i)
  exact ⟨div_nonneg (Nat.cast_nonneg _) hp.le,(div_le_one hp).mpr (Nat.cast_le.mpr hj)⟩

private theorem rung_box {i k : ℕ} (hk : k ≤ G.w i + G.w (i+1))
    {x : Node} (hx : x ∈ rung Z i k) :
    pos G x ∈ Icc (G.s i) (G.s (i+1)) ×ˢ Icc (0 : ℝ) 1 := by
  have hs := (G.strict (Nat.lt_succ_self i)).le
  obtain ⟨ha,hb⟩ := (Z i).bound k hk
  rcases (show x = (i,(Z i).a k) ∨ x = (i+1,(Z i).b k) from hx) with rfl | rfl
  · exact ⟨⟨le_rfl,hs⟩,row_height G ha⟩
  exact ⟨⟨hs,le_rfl⟩,row_height G hb⟩

private theorem cell_box (q : Face G.w) :
    cell G Z q ⊆ Icc (G.s q.val.1) (G.s (q.val.1+1)) ×ˢ Icc (0 : ℝ) 1 := by
  refine convexHull_min ?_ ((convex_Icc _ _).prod (convex_Icc _ _))
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with h | h
  · exact rung_box G Z q.property.le h
  exact rung_box G Z (Nat.succ_le_of_lt q.property) h

theorem cell_fst (q : Face G.w) {x : Plane} (hx : x ∈ cell G Z q) :
    G.s q.val.1 ≤ x.1 ∧ x.1 ≤ G.s (q.val.1+1) :=
  (cell_box G Z q hx).1

private theorem dist_wall (i j : ℕ) :
    dist (pos G (i,j)) (pos G (i,j+1)) = 1 / (G.w i : ℝ) := by
  rw [pos,pos,dist_prod_same_left,dist_comm,Real.dist_eq]
  dsimp only
  rw [← sub_div,Nat.cast_succ,add_sub_cancel_left,
    abs_of_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg _))]

private theorem dist_rung {i k : ℕ} (hk : k ≤ G.w i + G.w (i+1)) :
    dist (pos G (i,(Z i).a k)) (pos G (i+1,(Z i).b k)) ≤ δ (G.rank i) := by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  dsimp only [pos]
  refine max_le ?_ (((Z i).close k hk).trans (max_le (G.left i) (G.right i)))
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (G.strict (Nat.lt_succ_self i)).le)]
  exact G.step i

private theorem pair_dist {x y a b : Node} (h : ({x,y} : Set Node) = {a,b}) :
    dist (pos G x) (pos G y) = dist (pos G a) (pos G b) := by
  rcases pair_eq_pair_iff.mp h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  exact dist_comm _ _

private theorem tolerance_nonneg (i : ℕ) : 0 ≤ δ (G.rank i) :=
  (sub_nonneg.mpr (G.strict (Nat.lt_succ_self i)).le).trans (G.step i)

private theorem dist_vertices (q : Face G.w) {x y : Node}
    (hx : x ∈ face Z q) (hy : y ∈ face Z q) :
    dist (pos G x) (pos G y) ≤ δ (G.rank q.val.1) := by
  by_cases he : x = y
  · rw [he,dist_self]
    exact tolerance_nonneg G _
  have hsub := pair_subset_iff.mpr (And.intro hx hy)
  rcases (classify Z q (ncard_pair he)).mp hsub with h | h | ⟨h,_⟩ | ⟨h,_⟩
  · rw [pair_dist G h]
    exact dist_rung G Z q.property.le
  · rw [pair_dist G h]
    exact dist_rung G Z (Nat.succ_le_of_lt q.property)
  · rw [pair_dist G h,dist_wall]
    exact G.left _
  rw [pair_dist G h,dist_wall]
  exact G.right _

/-- Every triangle stays in its assigned band and meets that band's
diameter bound, including on the boundary shared with the next band. -/
theorem size (q : Face G.w) :
    cell G Z q ⊆ band (G.rank q.val.1) ∧ Metric.diam (cell G Z q) ≤ δ (G.rank q.val.1) := by
  constructor
  · intro x hx
    obtain ⟨⟨hlo,hhi⟩,hy⟩ := cell_box G Z q hx
    exact ⟨⟨(G.lower _).trans hlo,hhi.trans (G.upper _)⟩,hy⟩
  rw [cell,convexHull_diam]
  apply Metric.diam_le_of_forall_dist_le (tolerance_nonneg G _)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact dist_vertices G Z q hx hy

end Quadrisecants.Zipper
