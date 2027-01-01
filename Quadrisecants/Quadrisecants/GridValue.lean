import Quadrisecants.GridSupport

/-!
# The index of a selected part of a planar fiber

Two marked grids have a common marked refinement. On that refinement,
the cells with nonzero contribution remember only membership in the
specified part of the fiber.
-/

namespace Quadrisecants.Grid.Diagram
open Set Family Filter Trace
open scoped Classical
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (D : Diagram f) {y : Y} {V W : Set X} {w v : Field} {n m : ℕ}

abbrev marked (y : Y) (V : Set X) (n : ℕ) (w : Field) :=
  Marks f D.p D.R y (flag V) n w

theorem available (h : IndexValid f y V) :
    ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ w, D.marked y V n w :=
  (eventually_gt_atTop 0).and (marks_fine D.proper D.proj (D.inj y) D.R h)

theorem independent (h : IndexValid f y V) (hn : 0 < n) (hm : 0 < m)
    (hw : D.marked y V n w) (hv : D.marked y V m v) :
    D.value y n w = D.value y m v := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (D.available h)
  have le : k ≤ n*(m*(k+1)) := (Nat.le_succ k).trans
    ((Nat.le_mul_of_pos_left _ hm).trans (Nat.le_mul_of_pos_left _ hn))
  obtain ⟨u,hu⟩ := (hk _ le).2
  have e := D.refine_value (Nat.mul_pos hm (Nat.succ_pos k)) hw hu
  rw [Nat.mul_left_comm n m] at e hu
  exact e.symm.trans (D.refine_value (Nat.mul_pos hn (Nat.succ_pos k)) hv hu)

def count (y : Y) (V : Set X) : ℤ :=
  if h : ∃ z : ℤ, ∃ n w, 0 < n ∧ D.marked y V n w ∧ D.value y n w = z
  then h.choose else 0

theorem count_eq (h : IndexValid f y V) (hn : 0 < n) (hw : D.marked y V n w) :
    D.count y V = D.value y n w := by
  have ex : ∃ z : ℤ, ∃ n w, 0 < n ∧ D.marked y V n w ∧ D.value y n w = z :=
    ⟨_,n,w,hn,hw,rfl⟩
  rw [count, dite_eq_left ex]
  obtain ⟨m,v,hm,hv,e⟩ := ex.choose_spec
  exact e.symm.trans (D.independent h hm hn hv hw)

theorem count_empty (y : Y) : D.count y ∅ = 0 := by
  have he : D.marked y ∅ 1 (fun _ _ => 0) := by
    intro i hi j hj a ha hp
    simp [flag]
  rw [D.count_eq IndexValid.empty Nat.one_pos he]
  simp [value,pair]

theorem count_congr (h : IndexValid f y V) (g : IndexValid f y W)
    (e : piece f y V = piece f y W) : D.count y V = D.count y W := by
  obtain ⟨n,hn,w,hw⟩ := (D.available h).exists
  have hg : D.marked y W n w := by
    intro i hi j hj a ha hp
    have eq : a ∈ V ↔ a ∈ W := Set.ext_iff.mp e ⟨a,ha⟩
    rw [hw _ hi _ hj _ ha hp, flag, flag, if_congr eq rfl rfl]
  rw [D.count_eq h hn hw,D.count_eq g hn hg]

theorem count_add (h : IndexValid f y V) (g : IndexValid f y W)
    (e : Disjoint V W) :
    D.count y (V ∪ W) = D.count y V + D.count y W := by
  obtain ⟨n,⟨hn,w,hw⟩,_,v,hv⟩ := ((D.available h).and (D.available g)).exists
  have hu : D.marked y (V ∪ W) n (fun i j => w i j + v i j) := by
    intro i hi j hj a ha hp
    change w i j + v i j = _
    rw [hw i hi j hj a ha hp, hv i hi j hj a ha hp]
    by_cases hx : a ∈ V
    · have hy : a ∉ W := fun hy => disjoint_left.mp e hx hy
      simp [flag,hx,hy]
    · simp [flag,hx]
  rw [D.count_eq (h.union g) hn hu,D.count_eq h hn hw,D.count_eq g hn hv]
  simp only [value, pair, add_mul, Finset.sum_add_distrib]

end
end Quadrisecants.Grid.Diagram
