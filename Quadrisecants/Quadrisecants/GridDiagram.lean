import Quadrisecants.GridMesh
import Quadrisecants.GridFlux

/-! Planar representatives of the fibers of a proper map. -/

namespace Quadrisecants.Grid
open Set Family

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

structure Diagram (f : X → Y) where
  R : Rect
  p : X → Base
  d : Y → Base → ℂ
  proper : IsProperMap f
  proj : Continuous p
  inj : ∀ y, InjOn p (f ⁻¹' {y})
  cont : ContinuousOn (Function.uncurry d) (univ ×ˢ R.base)
  inside : ∀ y x, x ∈ R.base → d y x = 0 → x ∈ interior R.base
  hit : ∀ y x, x ∈ R.base → d y x = 0 → ∃ t, f t = y ∧ p t = x

variable {n i j : ℕ} {w : ℕ → ℤ}

theorem exposed.le (h : exposed n w j) : j ≤ n := by
  rcases h with rfl | rfl | ⟨k,_,h,_⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · exact h.le

theorem exposed.conflict {a b : ℝ} (hab : a ≤ b) (hn : 0 < n)
    (h : exposed n w j) (hs : node a b n j ∈ Ioo a b)
    (c : ℤ) (hc : ∀ k, k < n → node a b n j ∈ span a b n k → w k = c) : False := by
  rcases h with rfl | rfl | ⟨k,rfl,hk,ne⟩
  · exact hs.1.ne (node_zero _ _ _).symm
  · exact hs.2.ne (node_last a b hn)
  · have e (l : ℕ) := node_mono hab n (Nat.le_succ l)
    exact ne ((hc k (Nat.lt_of_succ_lt hk) (right_mem_Icc.mpr (e k))).trans
      (hc _ hk (left_mem_Icc.mpr (e _))).symm)

namespace Diagram
variable (D : Diagram f)

theorem slice (y : Y) : ContinuousOn (D.d y) D.R.base :=
  D.cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨mem_univ _,hx⟩)

theorem along {a b : ℝ} {γ : ℝ → Base} (c : Continuous γ)
    (h : MapsTo γ (Icc a b) D.R.base) :
    ContinuousOn (Function.uncurry (fun y t => D.d y (γ t))) (univ ×ˢ Icc a b) :=
  D.cont.comp (continuous_fst.prodMk (c.comp continuous_snd)).continuousOn
    (fun _ ht => ⟨mem_univ _,h ht.2⟩)

end Diagram

end Quadrisecants.Grid
