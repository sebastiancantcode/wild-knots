import Quadrisecants.GridSpace
import Quadrisecants.GridEdge

/-! Realizations of all cells of the closed cubic grid.
Each face is shared by the two cubes in its incidence equation.
The same edge belongs to two faces of each of its two normal types. -/

namespace Quadrisecants.LiftedSplit.Grid
open Set
noncomputable section

def Axis.index : Axis → Fin 3
  | .x => 0
  | .y => 1
  | .z => 2

theorem Axis.index_injective : Function.Injective Axis.index := by
  intro a b
  cases a <;> cases b <;> decide

theorem coord_tip (a : Axis) (p : Cube) (i : Fin 3) :
    coord (tip (a,p)) i = coord p i + if i = a.index then 1 else 0 := by
  obtain ⟨l,m,n⟩ := p
  cases a <;> fin_cases i <;> simp [coord,tip,Axis.index]

theorem coord_below (a : Axis) (p : Cube) (i : Fin 3) :
    coord (below (a,p)) i = coord p i - if i = a.index then 1 else 0 := by
  obtain ⟨l,m,n⟩ := p
  cases a <;> fin_cases i <;> simp [coord,below,Axis.index]

def vertex (n : ℕ) (p : Cube) : Space := fun i => (coord p i : ℝ) / 2^n

def vertexCell (n : ℕ) (p : Cube) : Set Space := {vertex n p}
def edgeCell (n : ℕ) (e : Edge) : Set Space := Icc (vertex n e.2) (vertex n (tip e))
def faceCell (n : ℕ) (f : Face) : Set Space := cell n f.2 ∩ cell n (below f)

theorem vertex_le_tip (n : ℕ) (e : Edge) : vertex n e.2 ≤ vertex n (tip e) := by
  obtain ⟨a,p⟩ := e
  intro i
  apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ 2^n)
  rw [coord_tip]
  exact Int.cast_le.mpr (le_add_of_nonneg_right (by split <;> decide))

theorem vertexCell_edge (n : ℕ) (e : Edge) :
    vertexCell n e.2 ⊆ edgeCell n e :=
  singleton_subset_iff.mpr (left_mem_Icc.mpr (vertex_le_tip n e))

theorem tipCell_edge (n : ℕ) (e : Edge) :
    vertexCell n (tip e) ⊆ edgeCell n e :=
  singleton_subset_iff.mpr (right_mem_Icc.mpr (vertex_le_tip n e))

theorem faceCell_cell (n : ℕ) (f : Face) : faceCell n f ⊆ cell n f.2 :=
  inter_subset_left

theorem faceCell_below (n : ℕ) (f : Face) : faceCell n f ⊆ cell n (below f) :=
  inter_subset_right

theorem mem_faceCell {n : ℕ} {a : Axis} {p : Cube} {x : Space} :
    x ∈ faceCell n (a,p) ↔ x ∈ cell n p ∧ x a.index = vertex n p a.index := by
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h,le_antisymm ?_ (h.1 a.index)⟩
    have eq := h'.2 a.index
    change x a.index ≤ ((coord (below (a,p)) a.index : ℝ) + 1)/2^n at eq
    simpa [coord_below,vertex] using eq
  · rintro ⟨h,e⟩
    refine ⟨h,?_,?_⟩
    · intro i
      change vertex n (below (a,p)) i ≤ x i
      have le : vertex n (below (a,p)) i ≤ vertex n p i := by
        have hz := vertex_le_tip n (a,below (a,p)) i
        rwa [tip_below] at hz
      exact le.trans (h.1 i)
    · intro i
      change x i ≤ ((coord (below (a,p)) i : ℝ) + 1)/2^n
      by_cases hi : i = a.index
      · subst i
        simp [e,vertex,coord_below]
      · simpa [coord_below,hi] using h.2 i

theorem edgeCell_cell (n : ℕ) (e : Edge) : edgeCell n e ⊆ cell n e.2 := by
  obtain ⟨a,p⟩ := e
  intro x hx
  refine ⟨hx.1,fun i => (hx.2 i).trans ?_⟩
  change (coord (tip (a,p)) i : ℝ) / 2^n ≤ ((coord p i : ℝ) + 1) / 2^n
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [coord_tip,Int.cast_add]
  exact add_le_add le_rfl (by split <;> simp)

theorem edgeCell_face (n : ℕ) {a b : Axis} (h : a ≠ b) (p : Cube) :
    edgeCell n (a,p) ⊆ faceCell n (b,p) := by
  intro x hx
  apply mem_faceCell.mpr
  refine ⟨edgeCell_cell n (a,p) hx,le_antisymm ?_ (hx.1 b.index)⟩
  have eq : vertex n (tip (a,p)) b.index = vertex n p b.index := by
    simp [vertex,coord_tip,Axis.index_injective.ne h.symm]
  exact (hx.2 b.index).trans_eq eq

theorem edgeCell_face_below (n : ℕ) {a b c : Axis} (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (p : Cube) :
    edgeCell n (a,p) ⊆ faceCell n (b,below (c,p)) := by
  intro x hx
  apply mem_faceCell.mpr
  refine ⟨(edgeCell_face n ac p hx).2,?_⟩
  rw [(mem_faceCell.mp (edgeCell_face n ab p hx)).2]
  simp [vertex,coord_below,Axis.index_injective.ne bc]

theorem edgeCell_compact (n : ℕ) (e : Edge) : IsCompact (edgeCell n e) := isCompact_Icc
theorem edgeCell_convex (n : ℕ) (e : Edge) : Convex ℝ (edgeCell n e) := convex_Icc _ _
theorem edgeCell_nonempty (n : ℕ) (e : Edge) : (edgeCell n e).Nonempty :=
  nonempty_Icc.mpr (vertex_le_tip n e)

theorem faceCell_compact (n : ℕ) (f : Face) : IsCompact (faceCell n f) :=
  (cell_compact n f.2).inter (cell_compact n (below f))

theorem faceCell_convex (n : ℕ) (f : Face) : Convex ℝ (faceCell n f) :=
  (cell_convex n f.2).inter (cell_convex n (below f))

theorem faceCell_nonempty (n : ℕ) (f : Face) : (faceCell n f).Nonempty := by
  obtain ⟨a,p⟩ := f
  exact (edgeCell_nonempty n (a.next,p)).mono
    (edgeCell_face n (show a.next ≠ a by cases a <;> decide) p)

end
end Quadrisecants.LiftedSplit.Grid
