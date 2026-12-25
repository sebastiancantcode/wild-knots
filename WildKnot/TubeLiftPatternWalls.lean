module

public import WildKnot.TubeLiftPatternWallAvoid
public import WildKnot.PathBarWalls
public import WildKnot.FramingWallAtlas

@[expose] public section

/-!
# Wall atlas on the complement of the clasp

Take the wall labels of the diagram in a continuous angular coordinate
centered at each point. At the seam the translated labels agree. The upper
edges of the walls have been removed from the domain and the products of
local jumps agree in the two orders, giving a grid of compatible gauges.
-/

namespace WildKnot.Clasp.Wall
open Topology Filter Fox
noncomputable section

private theorem comparisons {u v : ℝ} (h : u < v) :
    u < v ∧ u ≤ v ∧ ¬ v ≤ u ∧ ¬ v < u :=
  ⟨h,h.le,h.not_ge,h.not_gt⟩

set_option maxHeartbeats 1500000 in
theorem across_seam (x y z : ℝ) (lo : -1 < x) (hi : x < 0) :
    raw (x + 100) y z = raw x y z := by
  have hh (a : Bool) : jumps horizontal (x+100) y z a = jumps horizontal x y z a := by
    have h : x + 100 - 120 = x - 20 := by ring
    have la : -70 < x := by linarith
    have lb : -30 < x := by linarith
    have lc : x < 20 := by linarith
    have ld : x < 30 := by linarith
    have le' : x < 40 := by linarith
    have lf : x < 50 := by linarith
    have lg : x < 60 := by linarith
    have lh : x < 70 := by linarith
    have ra : 20 < x+100 := by linarith
    have rb : 30 < x+100 := by linarith
    have rc : 40 < x+100 := by linarith
    have rd : 50 < x+100 := by linarith
    have re' : 60 < x+100 := by linarith
    have rf : 70 < x+100 := by linarith
    have rg : 0 < x+100 := by linarith
    have rh : x+100 < 100 := by linarith
    cases a <;>
      simp [jumps, horizontal, Step.jump, h, comparisons la, comparisons lb,
        comparisons lc, comparisons ld, comparisons le', comparisons lf,
        comparisons lg, comparisons lh, comparisons ra, comparisons rb,
        comparisons rc, comparisons rd, comparisons re', comparisons rf,
        comparisons rg, comparisons rh, comparisons hi]
  have hv (a : Bool) : jumps vertical y (x+100) z a = jumps vertical y x z a := by
    have h : ∀ s ∈ vertical, x ≠ s.fixed := by
      simp [vertical]
      repeat' first | constructor | linarith
    have h' : ∀ s ∈ vertical, x + 100 ≠ s.fixed := by
      simp [vertical]
      repeat' first | constructor | linarith
    rw [jumps_absent y z h,jumps_absent y z h']
  simp only [raw,hh,hv]

theorem regular (p : Complement) :
    ∀ᶠ q in 𝓝 p, raw (X q) (Y q) (Z q) =
      (raw (X p) (Y p) (Z p)).restrict (delta p q).1 (delta p q).2 := by
  let x (q : Complement) := X p + (delta p q).1
  have hc : ContinuousAt x p := continuousAt_const.add (delta_cont p).fst
  have hx : x p = X p := by simp [x,delta_zero]
  have h := raw_regular hc Y_cont.continuousAt Z_cont.continuousAt
    (hx.symm ▸ horizontal_gap p) (hx.symm ▸ vertical_gap p)
  filter_upwards [h,X_near p] with q hq hq'
  have he : raw (X q) (Y q) (Z q) = raw (x q) (Y q) (Z q) := by
    rcases hq' with hu | ⟨ha,hb,hl,he⟩
    · rw [hu]
    rw [he,across_seam _ _ _ hl hb]
    simp only [x,ha,zero_add]
  rw [he,hq,hx,delta_snd]
  simp [x]

def grid : GRID Complement Link where
  code p := raw (X p) (Y p) (Z p)
  ok p := raw_ok _ _ _ (X_bound p) (Y_bound p) (Z_bound p)
  delta := delta
  zero := delta_zero
  cont := delta_cont
  add := delta_add
  regular := regular

end
end WildKnot.Clasp.Wall
