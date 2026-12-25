module

public import WildKnot.SingularTransfer
public import WildKnot.CompactLineMotion
public import WildKnot.SingularLine

@[expose] public section

/-!
# The complement of a single proper line

A Tietze extension supplies a controlled motion of the closed obstacles.
The threefold suspension argument then gives a filling in the Euclidean
open pair, and the collar homotopy transfers it to the required disk pair.
This proof is independent of Alexander duality.
-/

open Set

namespace WildKnot.Cut
noncomputable section
open Standard Singular

variable {η : ℝ} (L : Line Disk η)

theorem Line.exterior_fill (b : ℝ) {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (h : L.Within b r) (n : ℕ) :
    RelativeVanish n (Collar.region b (diskIncl '' L.positiveRay b)) (Collar.shell b r) := by
  have hY : IsOpen (Collar.shell b r) :=
    (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_const continuous_snd.norm)
  have hYX : Collar.shell b r ⊆ Collar.region b (diskIncl '' L.positiveRay b) := by
    intro y hy
    refine ⟨hy.1,?_⟩
    rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact hy.2.not_ge (L.within_closed b h hu)
  obtain ⟨R,H,hR,h0,hx,hy,h1,hb⟩ := L.motion b hr hr' h
  exact relative_of_motion (L.region_open b) hY hYX hR H h0 hx hy h1 hb n

/-- The one-line comparison in all geometric degrees. -/
theorem Line.singleLine (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(L.curve u).2.val‖ ≤ d) (n : ℕ) : SingleLine L n := by
  intro b
  obtain ⟨c,hc,hc'⟩ := exists_between hd'
  obtain ⟨r,hr,hr'⟩ := exists_between hc'
  let D : Collar := ⟨c,r,2*η,hd.trans_lt hc,hr,hr',mul_nonneg (by norm_num) L.positive.le⟩
  have hL : L.Within b r := fun u => (hy u).trans (hc.trans hr).le
  have ha : ∀ y ∈ diskIncl '' L.positiveRay b, b < y.1 → ‖y.2‖ ≤ D.c := by
    rintro _ ⟨_,⟨u,_,rfl⟩,rfl⟩ _
    exact (hy u).trans hc.le
  change RelativeVanish n (diskIncl '' L.V b) (diskIncl '' side rim (b+2*η))
  rw [L.image_V,Line.image_side]
  exact D.transfer ha (L.exterior_fill b ((hd.trans_lt hc).trans hr) hr' hL n)

/-- The degrees used in the window argument. -/
theorem singleLine (d : ℝ) (hd : 0 ≤ d) (hd' : d < 1)
    (hy : ∀ u, ‖(L.curve u).2.val‖ ≤ d) : ∀ n ≤ 2, SingleLine L n :=
  fun n _ => L.singleLine d hd hd' hy n

end
end WildKnot.Cut
