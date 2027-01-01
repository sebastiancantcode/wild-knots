import Quadrisecants.EdgeCenter
import Quadrisecants.CellSize
import Quadrisecants.Slice
import Quadrisecants.Rails

/-!
# Crossing points in strip coordinates

Midpoints on rows have integral row indices. Midpoints on transverse
edges fall strictly between two rows, where strict ordering of the
levels distinguishes them. Only the entrance lies on the finite end.
-/
noncomputable section
namespace Quadrisecants.Zipper

open Set Crossings

variable {δ : ℕ → ℝ} (G : Spacing.Grid δ) (Z : Rows G.w) (C : Rails G.w)

def mid (u : Vert (mesh Z C)) := center (pos G) u.val

theorem center_wall (i j : ℕ) : center (pos G) (wall i j) =
    (G.s i, ((j : ℝ) / G.w i + ((j+1 : ℕ) : ℝ) / G.w i) / 2) := by
  rw [wall,center_pair _ _ _ (by simp)]
  simp only [pos, add_self_div_two]

theorem center_rung (i k : ℕ) : center (pos G) (rung Z i k) =
    (along (G.s i) (G.s (i+1)) (1/2), level G Z i k (1/2)) := by
  rw [rung,center_pair _ _ _ (by simp)]
  simp only [pos,level,along,Prod.mk.injEq]
  constructor <;> ring

private theorem half : (1/2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num

theorem mid_inj : Function.Injective (mid G Z C) := by
  intro u v e
  apply Subtype.ext
  change center (pos G) u.val = center (pos G) v.val at e
  rcases vert_type Z C u with ⟨i,j,_,eu⟩|⟨i,k,_,hk,eu⟩ <;>
    rcases vert_type Z C v with ⟨x,y,_,ev⟩|⟨x,l,_,hl,ev⟩ <;>
    rw [eu,ev] at e ⊢ <;> simp only [center_wall,center_rung] at e
  · obtain ⟨hx,hy⟩ := Prod.mk.inj e
    obtain rfl := G.strict.injective hx
    have hj : j = y := row_midpoint_injective (G.pos i) hy
    rw [hj]
  · exact (along_ne_row G x i half (Prod.mk.inj e).1.symm).elim
  · exact (along_ne_row G i x half (Prod.mk.inj e).1).elim
  · obtain ⟨rfl,rfl,_⟩ := rung_unique G Z half half hk.le hl.le e
    rfl

theorem off_mid (u : Vert (mesh Z C)) (q : Face G.w) :
    mid G Z C u ∉ region G Z q := by
  intro hx
  unfold mid at hx
  rcases vert_type Z C u with ⟨i,j,_,eu⟩|⟨i,k,_,hk,eu⟩
  · rw [eu,center_wall] at hx
    exact region_ne_row G Z hx i rfl
  · rw [eu,center_rung] at hx
    exact region_ne_rung G Z hx half hk.le rfl

theorem mid_front (u : Vert (mesh Z C)) (hx : (mid G Z C u).1 = 0) :
    u = origin (mesh Z C) := by
  unfold mid at hx
  rw [← G.start] at hx
  rcases vert_type Z C u with ⟨i,j,hj,eu⟩|⟨i,k,_,_,eu⟩
  · rw [eu,center_wall] at hx
    have : i = 0 := G.strict.injective hx
    subst i
    have hm : Mixed C.col u.val := u.property.1
    rw [eu] at hm
    exact Subtype.ext (eu.trans (congrArg (wall 0) ((gate_iff C hj).mp hm)))
  · rw [eu,center_rung] at hx
    exact (along_ne_row G i 0 half hx).elim

def strip : Set Plane := Ici 0 ×ˢ Ioo 0 1

theorem mid_strip (u : Vert (mesh Z C)) : mid G Z C u ∈ strip := by
  have hn (i : ℕ) : 0 ≤ G.s i := G.start.symm.le.trans (G.strict.monotone (Nat.zero_le i))
  unfold mid
  rcases vert_type Z C u with ⟨i,j,hj,eu⟩|⟨i,k,hp,hk,eu⟩
  · rw [eu,center_wall]
    exact ⟨hn i,row_midpoint hj⟩
  rw [eu,center_rung]
  refine ⟨(hn i).trans (row_mem G i half).1.le,?_,?_⟩
  · have lo := level_strict G Z half hp hk.le
    rwa [level_zero] at lo
  · have hi := level_strict G Z half hk le_rfl
    rwa [level_last] at hi

theorem mid_cell (u : Vert (mesh Z C)) (q : Face G.w)
    (hu : u.val ⊆ face Z q) : mid G Z C u ∈ cell G Z q := by
  have he := u.property.1.ncard
  obtain ⟨a,b,hab,eq⟩ := ncard_eq_two.mp he
  unfold mid
  rw [eq] at hu ⊢
  exact center_mem (convex_convexHull ℝ _) hab
    (vertex G Z q _ (pair_subset_iff.mp hu).1) (vertex G Z q _ (pair_subset_iff.mp hu).2)

end Quadrisecants.Zipper
