import Quadrisecants.GridRegular
import Quadrisecants.GridData
import Quadrisecants.GridPath

/-! On a fixed grid only cells meeting the projected fiber can contribute. -/

namespace Quadrisecants.Grid.Diagram
open Set Family Face Finset
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (D : Diagram f) {y : Y} {c : X → ℤ} {w : Field} {n m i j : ℕ}

def field (y : Y) (n : ℕ) := data D.R (D.d y) n

def value (y : Y) (n : ℕ) (w : Field) := pair n w (D.field y n).curl

theorem support (hi : i < n) (hj : j < n) (ne : (D.field y n).curl i j ≠ 0) :
    ∃ a, f a = y ∧ D.p a ∈ cell D.R n i j := by
  by_contra he
  have sub := cell_sub D.R hi hj
  refine ne (circulation_zero (d := D.d y) (node_mono D.R.lr.le n (Nat.le_succ i))
    (node_mono (neg_le_self D.R.ht.le) n (Nat.le_succ j)) ((D.slice y).mono sub) ?_)
  intro z hz h0
  obtain ⟨a,ha,hp⟩ := D.hit _ _ (sub hz) h0
  exact he ⟨a,ha,hp.symm ▸ hz⟩

theorem horizontal_edge (h : Marks f D.p D.R y c n w)
    (hi : i < n) (hj : exposed n (w i) j) :
    Edge (fun s => phaseOf (D.d y) s (t D.R n j)) (x D.R n i) (x D.R n (i+1)) :=
  unit_edge (p := fun s => D.d y (s,t D.R n j))
    ((D.slice y).comp (continuous_id.prodMk continuous_const).continuousOn (horizontal D.R hi hj.le))
    (D.horizontal_ne h hi hj)

theorem vertical_edge (h : Marks f D.p D.R y c n w)
    (hi : exposed n (fun k => w k j) i) (hj : j < n) :
    Edge (phaseOf (D.d y) (x D.R n i)) (t D.R n j) (t D.R n (j+1)) :=
  unit_edge (p := fun s => D.d y (x D.R n i,s))
    ((D.slice y).comp (continuous_const.prodMk continuous_id).continuousOn (vertical D.R hi.le hj))
    (D.vertical_ne h hi hj)

theorem refine_value {v : Field} (hm : 0 < m)
    (h : Marks f D.p D.R y c n w) (g : Marks f D.p D.R y c (n*m) v) :
    D.value y (n*m) v = D.value y n w := by
  unfold value
  rw [pair_reduce n m _ w v]
  · apply Grid.compare _ _ (fun _ _ => 0)
    · intro i hi j hj
      rw [sub_self, add_zero]
      exact reduce_h D.R (D.d y) hm (D.horizontal_edge h hi hj)
    · intro j hj i hi
      rw [sub_self, add_zero]
      exact reduce_v D.R (D.d y) hm (D.vertical_edge h hi hj)
  · intro i hi j hj a ha b hb ne
    obtain ⟨s,hs,ps⟩ := D.support (block_lt hi ha) (block_lt hj hb) ne
    exact (g _ (block_lt hi ha) _ (block_lt hj hb) s hs ps).trans
      (h i hi j hj s hs (cell_refine D.R n i j ha hb ps)).symm

end
end Quadrisecants.Grid.Diagram
