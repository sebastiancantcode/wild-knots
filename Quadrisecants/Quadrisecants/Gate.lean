import Quadrisecants.Centers

/-! The entrance edge lies between any two boundary points that straddle
the change of sign and avoid its incident cell. -/
namespace Quadrisecants.Zipper

open Set Crossings

private theorem vertical {K : Set Plane} (hk : Convex ℝ K) {l r z : ℝ}
    (hl : (0,l) ∈ K) (hr : (0,r) ∈ K) (hz : z ∈ Icc l r) : (0,z) ∈ K := by
  obtain ⟨u,v,hu,hv,h,e⟩ := (Convex.mem_Icc (hz.1.trans hz.2)).mp hz
  have he : u • ((0:ℝ),l) + v • ((0:ℝ),r) = ((0:ℝ),z) := by
    apply Prod.ext
    · simp
    · exact e
  rw [← he]
  exact hk hl hr hu hv h

variable {δ : ℕ → ℝ} (G : Spacing.Grid δ) (Z : Rows G.w) (C : Rails G.w)

theorem start_between {a b d : ℝ} {f : Plane → ℝ}
    (ha : a < d) (hb : d < b) (hcol : ∀ i, C.col i = true ↔ f (pos G i) < 0)
    (hf : ∀ y ∈ Set.Icc (0:ℝ) 1, f (0,y) = y - d)
    (avoid : ∀ q, wall 0 C.gate ⊆ face Z q → (0,a) ∉ cell G Z q ∧ (0,b) ∉ cell G Z q) :
    ∃ t ∈ Set.Ioo a b, mid G Z C (Crossings.origin (mesh Z C)) = (0,t) := by
  let y (j : ℕ) := (j : ℝ) / G.w 0
  have hp : 0 < (G.w 0 : ℝ) := Nat.cast_pos.mpr (G.pos 0)
  have pos0 (j : ℕ) : pos G (0,j) = (0,y j) := by simp only [pos,y,G.start]
  have front (j : ℕ) (hj : j ≤ G.w 0) : y j < d ↔ j ≤ C.gate := by
    have hy : y j ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) hp.le, (div_le_one hp).mpr (Nat.cast_le.mpr hj)⟩
    have h' := hcol (0,j)
    rw [pos0, hf _ hy, sub_neg] at h'
    exact h'.symm.trans (C.front j hj)
  have hl := (front C.gate C.bound.le).mpr le_rfl
  have hr : d ≤ y (C.gate+1) := le_of_not_gt fun hlt =>
    (Nat.lt_succ_self _).not_ge ((front _ C.bound).mp hlt)
  obtain ⟨q,hq⟩ := (wall_one Z C.bound).exists
  obtain ⟨na,nb⟩ := avoid q hq
  rw [wall] at hq
  have hL := vertex G Z q (0,C.gate) (pair_subset_iff.mp hq).1
  have hR := vertex G Z q (0,C.gate+1) (pair_subset_iff.mp hq).2
  rw [pos0] at hL hR
  have hk : Convex ℝ (cell G Z q) := convex_convexHull ℝ _
  have hal : a < y C.gate := lt_of_not_ge fun hge =>
    na (vertical hk hL hR ⟨hge, ha.le.trans hr⟩)
  have hrb : y (C.gate+1) < b := lt_of_not_ge fun hge =>
    nb (vertical hk hL hR ⟨(hl.trans hb).le, hge⟩)
  refine ⟨(y C.gate + y (C.gate+1))/2, ⟨by linarith, by linarith⟩, ?_⟩
  change center (pos G) (wall 0 C.gate) = _
  rw [center_wall, G.start]

end Quadrisecants.Zipper
