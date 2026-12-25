module

public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Group labels on the walls of a planar grid

At a vertex, moving up and then right has to give the same label as
moving right and then up. This is precisely the compatibility condition
for the four local crossings. It allows a quadrant gauge to be recentered
anywhere nearby, up to a constant left factor.
-/

namespace WildKnot.Clasp.Wall

open Topology Filter
noncomputable section

/-- Vertical and horizontal crossing labels at a grid point. -/
structure Code (G : Type) [Group G] where
  left : G
  right : G
  down : G
  up : G

namespace Code

variable {G : Type} [Group G]

def ok (c : Code G) : Prop := c.down * c.right = c.left * c.up

def restrict (c : Code G) (x y : ℝ) : Code G where
  left := if y ≠ 0 then 1 else if x ≤ 0 then c.left else c.right
  right := if y ≠ 0 then 1 else if x < 0 then c.left else c.right
  down := if x ≠ 0 then 1 else if y ≤ 0 then c.down else c.up
  up := if x ≠ 0 then 1 else if y < 0 then c.down else c.up

def gauge (c : Code G) (x y : ℝ) : G :=
  if x < 0 then (if y < 0 then 1 else c.left)
  else (if y < 0 then c.down else c.down * c.right)

theorem nearby_sign (x : ℝ) :
    ∀ᶠ y in 𝓝 x, (x < 0 → y < 0) ∧ (0 < x → 0 < y) := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · filter_upwards [gt_mem_nhds h] with y hy
    exact ⟨fun _ => hy,fun h' => False.elim (h.not_gt h')⟩
  · simp
  · filter_upwards [lt_mem_nhds h] with y hy
    exact ⟨fun h' => False.elim (h.not_gt h'),fun _ => hy⟩

theorem local_eq {c : Code G} (h : c.ok) (x y : ℝ) :
    ∀ᶠ p in 𝓝 (x,y), c.gauge p.1 p.2 =
      c.gauge x y * ((c.restrict x y).gauge 0 0)⁻¹ * (c.restrict x y).gauge (p.1 - x) (p.2 - y) := by
  filter_upwards [(continuous_fst.tendsto (x,y)).eventually (nearby_sign x),
    (continuous_snd.tendsto (x,y)).eventually (nearby_sign y)] with p ha hb
  unfold ok at h
  rcases lt_trichotomy x 0 with hx|rfl|hx <;> rcases lt_trichotomy y 0 with hy|rfl|hy
  · simp [gauge,restrict,hx,hx.ne,hy,hy.ne,ha.1 hx,hb.1 hy]
  · simp [gauge,restrict,hx,hx.le,hx.ne,ha.1 hx]
  · simp [gauge,restrict,hx,hx.ne,hy.not_gt,hy.ne',ha.1 hx,(hb.2 hy).not_gt]
  · simp [gauge,restrict,hy,hy.le,hy.ne,hb.1 hy]
  · simp [gauge,restrict]
  · simp [gauge,restrict,hy.not_gt,hy.not_ge,hy.ne',(hb.2 hy).not_gt,h,mul_assoc]
  · simp [gauge,restrict,hx.not_gt,hx.ne',hy,hy.ne,(ha.2 hx).not_gt,hb.1 hy]
  · simp [gauge,restrict,hx.not_gt,hx.not_ge,hx.ne',(ha.2 hx).not_gt,mul_assoc]
  · simp [gauge,restrict,hx.not_gt,hx.ne',hy.not_gt,hy.ne',(ha.2 hx).not_gt,(hb.2 hy).not_gt]

end Code

/-- An atlas of planar grids, in coordinates centered at each point. -/
structure GRID (X G : Type) [TopologicalSpace X] [Group G] where
  code : X → Code G
  ok : ∀ x, (code x).ok
  delta : X → X → ℝ × ℝ
  zero : ∀ x, delta x x = (0,0)
  cont : ∀ x, ContinuousAt (delta x) x
  add : ∀ x, ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, delta x z = delta x y + delta y z
  regular : ∀ x, ∀ᶠ y in 𝓝 x, code y = (code x).restrict (delta x y).1 (delta x y).2

end
end WildKnot.Clasp.Wall
