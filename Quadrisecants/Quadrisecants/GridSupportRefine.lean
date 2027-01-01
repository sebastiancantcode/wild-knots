import Quadrisecants.GridSupportCells
import Quadrisecants.GridSpaceRefine
import Quadrisecants.GridEdgeRefine

/-! Geometric refinement of vertices, edges, and faces. -/

namespace Quadrisecants.LiftedSplit.Grid
open Set
noncomputable section

@[simp] theorem coord_corner (p : Cube) (i : Fin 3) :
    coord (corner p) i = 2 * coord p i := by
  fin_cases i <;> rfl

theorem vertex_corner (n : ℕ) (p : Cube) : vertex (n+1) (corner p) = vertex n p := by
  funext i
  simp only [vertex,coord_corner,Int.cast_mul,Int.cast_ofNat,pow_succ']
  rw [mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem vertexCell_corner (n : ℕ) (p : Cube) :
    vertexCell (n+1) (corner p) = vertexCell n p := by
  rw [vertexCell,vertex_corner,vertexCell]

theorem faceCell_parent (n : ℕ) {f : Face} (h : external f) :
    faceCell (n+1) f ⊆ faceCell n (coarse f) := by
  intro x hx
  refine ⟨cell_parent n f.2 hx.1,?_⟩
  rw [← show parent (below f) = below (coarse f) from h]
  exact cell_parent n _ hx.2

theorem edgeCell_first (n : ℕ) (a : Axis) (p : Cube) :
    edgeCell (n+1) (a,corner p) ⊆ edgeCell n (a,p) := by
  have le := vertex_le_tip (n+1) (a,tip (a,corner p))
  rw [tip_tip_corner,vertex_corner] at le
  exact Icc_subset_Icc (vertex_corner n p).symm.le le

theorem edgeCell_second (n : ℕ) (a : Axis) (p : Cube) :
    edgeCell (n+1) (a,tip (a,corner p)) ⊆ edgeCell n (a,p) := by
  refine Icc_subset_Icc ((vertex_corner n p).symm.le.trans
    (vertex_le_tip (n+1) (a,corner p))) ?_
  rw [tip_tip_corner,vertex_corner]

theorem edgeCell_parent (n : ℕ) {e : Edge} (h : externalEdge e) :
    edgeCell (n+1) e ⊆ edgeCell n (coarse e) := by
  obtain ⟨a,q⟩ := e
  change edgeCell (n+1) (a,q) ⊆ edgeCell n (a,parent q)
  by_cases he : external (a,q)
  · have sub := edgeCell_first n a (parent q)
    rwa [(corner_iff a (parent q) q).mpr ⟨rfl,h,he⟩] at sub
  · have sub := edgeCell_second n a (parent q)
    rwa [(tip_corner_iff a (parent q) q).mpr ⟨rfl,h,he⟩] at sub

theorem edgeCell_children (n : ℕ) (a : Axis) (p : Cube) :
    edgeCell n (a,p) = edgeCell (n+1) (a,corner p) ∪
      edgeCell (n+1) (a,tip (a,corner p)) := by
  refine Subset.antisymm ?_ (union_subset (edgeCell_first ..) (edgeCell_second ..))
  intro x hx
  let m := vertex (n+1) (tip (a,corner p))
  have lo : vertex n p ≤ m := (vertex_corner n p).symm.le.trans
    (vertex_le_tip (n+1) (a,corner p))
  have hi : m ≤ vertex n (tip (a,p)) := by
    have le := vertex_le_tip (n+1) (a,tip (a,corner p))
    rw [tip_tip_corner,vertex_corner] at le
    exact le
  have eq (i : Fin 3) (h : i ≠ a.index) :
      vertex n (tip (a,p)) i = vertex n p i := by simp [vertex,coord_tip,h]
  rcases le_total (x a.index) (m a.index) with left | right
  · refine Or.inl ⟨(vertex_corner n p).le.trans hx.1,?_⟩
    intro i
    by_cases hi : i = a.index
    · subst i
      exact left
    exact ((hx.2 i).trans_eq (eq i hi)).trans (lo i)
  · refine Or.inr ⟨?_,?_⟩
    · intro i
      by_cases h : i = a.index
      · subst i
        exact right
      exact ((hi i).trans_eq (eq i h)).trans (hx.1 i)
    · rw [tip_tip_corner,vertex_corner]
      exact hx.2

theorem external_iff_coord (a : Axis) (q : Cube) :
    external (a,q) ↔ coord q a.index = 2 * coord (parent q) a.index := by
  obtain ⟨i,j,k⟩ := q
  cases a <;> simp [external,coarse,parent,below,coord,Axis.index] <;> omega

theorem faceCell_children (n : ℕ) (f : Face) :
    faceCell n f = ⋃ g ∈ {g | external g ∧ coarse g = f}, faceCell (n+1) g := by
  obtain ⟨a,p⟩ := f
  ext x
  constructor
  · intro hx
    obtain ⟨hp,hx'⟩ := mem_faceCell.mp hx
    rw [cell_children] at hp
    obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp hp
    have eq := (mem_children _ _).mp hq
    have up : vertex (n+1) q a.index ≤ vertex (n+1) (corner p) a.index := by
      rw [vertex_corner,← hx']
      exact hxq.1 a.index
    have le : coord q a.index ≤ coord (corner p) a.index :=
      Int.cast_le.mp ((div_le_div_iff_of_pos_right
        (show (0:ℝ) < 2^(n+1) by positivity)).mp up)
    rw [coord_corner] at le
    have hq' : coord q a.index = 2 * coord p a.index := by
      have := congrFun (congrArg coord eq) a.index
      rw [coord_parent] at this
      omega
    have he : external (a,q) := (external_iff_coord ..).mpr (by rw [eq,hq'])
    refine mem_iUnion₂.mpr ⟨(a,q),⟨he,by rw [coarse,eq]⟩,mem_faceCell.mpr ⟨hxq,?_⟩⟩
    rw [hx',← vertex_corner n p]
    simp only [vertex,coord_corner,hq']
  · intro hx
    obtain ⟨g,⟨he,hg⟩,hxg⟩ := mem_iUnion₂.mp hx
    rw [← hg]
    exact faceCell_parent n he hxg

end
end Quadrisecants.LiftedSplit.Grid
