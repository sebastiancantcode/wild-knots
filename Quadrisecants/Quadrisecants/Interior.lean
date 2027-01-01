import Quadrisecants.Slice
import Quadrisecants.CellSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive barycentric coordinates in a staircase triangle

The sum of the weights on the right row gives the horizontal slice.
On the advancing row, the two positive weights put the height strictly
between the old and new rungs. Reordering the three vertices does not
affect this argument.
-/

namespace Quadrisecants.Zipper

open Set

private lemma left_slice {x y l h z r t u : ℝ} (hl : l < h)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r + t + u = 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, r*x + t*x + u*y = along x y s ∧
      along l z s < r*l + t*h + u*z ∧ r*l + t*h + u*z < along h z s := by
  refine ⟨u,⟨hu,by linarith⟩,?_⟩
  unfold along
  rw [show 1 - u = r + t by linarith only [hs]]
  refine ⟨by ring,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hl ht]
  · linarith only [mul_lt_mul_of_pos_left hl hr]

private lemma right_slice {x y l h z r t u : ℝ} (hl : l < h)
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r + t + u = 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, r*x + t*y + u*y = along x y s ∧
      along z l s < r*z + t*l + u*h ∧ r*z + t*l + u*h < along z h s := by
  refine ⟨t+u,⟨add_pos ht hu,by linarith⟩,?_⟩
  unfold along
  rw [show 1 - (t + u) = r by linarith only [hs]]
  refine ⟨by ring,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_left hl hu]
  · linarith only [mul_lt_mul_of_pos_left hl ht]

variable {δ : ℕ → ℝ} (G : Spacing.Grid δ)

private def PositiveHullIn (W : Set Plane) (a b c : Node) : Prop :=
  ∀ r t u : ℝ, 0 < r → 0 < t → 0 < u → r + t + u = 1 →
    r • pos G a + t • pos G b + u • pos G c ∈ W

private lemma reorder {W : Set Plane} {a b c x y z : Node}
    (he : ({a,b,c} : Set Node) = {x,y,z}) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (h : PositiveHullIn G W x y z) : PositiveHullIn G W a b c := by
  have swap₁ {i j k} (h' : PositiveHullIn G W i j k) : PositiveHullIn G W j i k := by
    intro r t u hr ht hu hs
    simpa only [add_comm (t • pos G i) (r • pos G j)] using
      h' t r u ht hr hu (by rw [add_comm t r]; exact hs)
  have swap₂ {i j k} (h' : PositiveHullIn G W i j k) : PositiveHullIn G W i k j := by
    intro r t u hr ht hu hs
    simpa only [add_right_comm (r • pos G i) (u • pos G j) (t • pos G k)] using
      h' r u t hr hu ht (by rw [add_right_comm r u t]; exact hs)
  have hx : x ∈ ({a,b,c} : Set Node) := by rw [he]; simp
  have hy : y ∈ ({a,b,c} : Set Node) := by rw [he]; simp
  have hz : z ∈ ({a,b,c} : Set Node) := by rw [he]; simp
  simp only [mem_insert_iff,mem_singleton_iff] at hx hy hz
  have h₁ := swap₁ h
  have h₂ := swap₂ h
  have h₃ := swap₂ h₁
  have h₄ := swap₁ h₂
  have h₅ := swap₁ h₃
  grind only

private lemma row_increase (i j : ℕ) :
    (j : ℝ) / G.w i < ((j + 1 : ℕ) : ℝ) / G.w i :=
  div_lt_div_of_pos_right (Nat.cast_lt.mpr (Nat.lt_succ_self j)) (Nat.cast_pos.mpr (G.pos i))

/-- Any strictly positive convex combination of the three vertices lies
in the open region bounded by the two consecutive rungs. -/
theorem interior_mem (Z : Rows G.w) (q : Face G.w) (a b c : Node)
    (he : ({a,b,c} : Set Node) = face Z q) {r t u : ℝ}
    (hr : 0 < r) (ht : 0 < t) (hu : 0 < u) (hs : r + t + u = 1) :
    r • pos G a + t • pos G b + u • pos G c ∈ region G Z q := by
  suffices h : PositiveHullIn G (region G Z q) a b c from h r t u hr ht hu hs
  rcases q with ⟨⟨i,k⟩,hq⟩
  dsimp only [face,rung] at he
  rcases (Z i).step k hq with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · rw [ha,hb] at he
    have hset : ({a,b,c} : Set Node) =
        {(i,(Z i).a k),(i,(Z i).a k + 1),(i+1,(Z i).b k)} := by
      rw [he]
      ext x
      simp only [mem_union,mem_insert_iff,mem_singleton_iff]
      tauto
    apply reorder G hset (by simp) (by simp) (by simp)
    intro r' t' u' hr' ht' hu' hs'
    dsimp only [region,mem_ofPred_eq,level,pos,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    rw [ha,hb]
    exact left_slice (row_increase G i ((Z i).a k)) hr' ht' hu' hs'
  · rw [ha,hb] at he
    have hset : ({a,b,c} : Set Node) =
        {(i,(Z i).a k),(i+1,(Z i).b k),(i+1,(Z i).b k + 1)} := by
      rw [he]
      ext x
      simp only [mem_union,mem_insert_iff,mem_singleton_iff]
      tauto
    apply reorder G hset (by simp) (by simp) (by simp)
    intro r' t' u' hr' ht' hu' hs'
    dsimp only [region,mem_ofPred_eq,level,pos,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul]
    rw [ha,hb]
    exact right_slice (row_increase G (i+1) ((Z i).b k)) hr' ht' hu' hs'

end Quadrisecants.Zipper
