module

public import WildKnot.TubeLiftPatternWallLocal
public import WildKnot.ClaspCoordinates

@[expose] public section

/-!
# Endpoints of the vertical walls

A discontinuity in a wall's height test is possible only on the knot.
For each closed interval of the table, substitute the affine parameter
of the corresponding original edge. The integer shift records the
appropriate lift of the first coordinate.
-/

namespace WildKnot.Clasp.Wall
open Miter Diagram TubeLift unitInterval
noncomputable section

theorem avoid (p : Complement) (i : Fin 12) (t : ℝ) (k : ℤ) {z : ℝ}
    (ht : 0 ≤ t ∧ t ≤ 1)
    (hx : eval (liftIndex i) ⟨t,ht⟩ Vertex.x = X p + 50 + 100*k)
    (hy : eval (liftIndex i) ⟨t,ht⟩ Vertex.y = Y p)
    (hz : eval (liftIndex i) ⟨t,ht⟩ Vertex.z = z) : Z p ≠ z := by
  intro h
  let u : I := ⟨t,ht⟩
  obtain ⟨a,b⟩ := on_core i u
  rw [point_eval,hx] at a
  rw [point_eval] at b
  apply p.property
  refine ⟨time i u, Prod.ext ?_ (Subtype.ext ?_)⟩
  · change (tube.original (axis _)).1 = _
    rw [a,← X_eq]
    exact (angle_eq _ _).mpr ⟨k,by ring⟩
  · change (tube.original (axis _)).2.val = _
    rw [b]
    apply Complex.ext
    · rw [yz_re]
      change eval _ u Vertex.y / 50 = _
      rw [hy,Y]
      ring
    · rw [yz_im]
      change eval _ u Vertex.z / 50 = _
      rw [hz,← h,Z]
      ring

local macro "edgeParameter" p:ident i:num t:term:max k:term:max : tactic =>
  `(tactic| apply avoid $p $i $t $k <;>
    norm_num [eval,liftIndex,Diagram.segment,edge,vertex,blend] at * <;>
    first | constructor <;> linarith | linarith)

set_option maxHeartbeats 2500000 in
theorem horizontal_gap (p : Complement) : ∀ s ∈ horizontal,
    Continuous s.ht ∧ s.Gap (X p) (Y p) (Z p) := by
  intro s hs
  simp only [horizontal,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by dsimp; fun_prop, ?_⟩ <;>
    intro h l r
  · edgeParameter p 3 ((60-X p)/90) (-1)
  · edgeParameter p 9 ((X p+30)/60) (-1)
  · edgeParameter p 11 ((X p+70)/90) (0)
  · edgeParameter p 1 ((X p-20)/40) (-1)
  · edgeParameter p 1 ((X p-20)/40) (-1)
  · edgeParameter p 3 ((60-X p)/90) (-1)
  · edgeParameter p 3 ((160-X p)/90) (-2)
  · edgeParameter p 5 ((70-X p)/20) (-2)
  · edgeParameter p 5 ((70-X p)/20) (-2)
  · edgeParameter p 6 ((50-X p)/10) (-2)
  · edgeParameter p 8 ((X p-40)/30) (-2)
  · edgeParameter p 9 ((X p-70)/60) (-2)
  · edgeParameter p 9 ((X p+30)/60) (-1)
  · edgeParameter p 9 ((X p+30)/60) (-1)
  · edgeParameter p 11 ((X p-30)/90) (-1)
  · edgeParameter p 11 ((X p+70)/90) (0)

set_option maxHeartbeats 2500000 in
theorem vertical_gap (p : Complement) : ∀ s ∈ vertical,
    Continuous s.ht ∧ s.Gap (Y p) (X p) (Z p) := by
  intro s hs
  simp only [vertical,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl <;> refine ⟨by dsimp; fun_prop, ?_⟩ <;>
    intro h l r
  · exact (Z_bound p).ne
  · edgeParameter p 0 ((Y p+20)/20) (-1)
  · edgeParameter p 2 (Y p/20) (-1)
  · edgeParameter p 4 ((20-Y p)/10) (-2)
  · edgeParameter p 7 ((10-Y p)/20) (-2)
  · edgeParameter p 10 ((-10-Y p)/10) (-1)

end
end WildKnot.Clasp.Wall
