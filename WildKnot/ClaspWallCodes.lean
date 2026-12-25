module

public import WildKnot.TubeLiftPatternWallData
public import WildKnot.ClaspWallPaths

@[expose] public section

/-!
# Reading the two transverse crossings

A point above height five can see the seam but no downward wall. The
sloping segments require their actual interval bounds in this check.
-/

namespace WildKnot.Clasp.Wall
open Fox
noncomputable section

theorem jumps_vanish {l : List Step} {x y z : ℝ} (after : Bool)
    (h : ∀ s ∈ l, y = s.fixed → s.lo ≤ x → x ≤ s.hi → s.ht x ≤ z) :
    jumps l x y z after = 1 := by
  unfold jumps
  apply List.prod_eq_one
  intro a ha
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
  unfold Step.jump
  refine ite_eq_right ?_
  rintro ⟨hy,hz,hu⟩
  apply hz.not_ge
  split at hu
  · exact h s hs hy hu.1 hu.2.le
  · exact h s hs hy hu.1.le hu.2

theorem high_code {x y z : ℝ} (hx : x ≠ 0) (hz : 5 < z) :
    raw x y z = ⟨1,1,1,1⟩ := by
  have hh (a : Bool) : jumps horizontal x y z a = 1 := by
    apply jumps_vanish
    intro s hs
    simp only [horizontal,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      intro _ hl hu <;> dsimp at hl hu ⊢ <;> linarith
  have hv (a : Bool) : jumps vertical y x z a = 1 := by
    apply jumps_vanish
    intro s hs
    simp only [vertical,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
    · exact fun h => (hx h).elim
    all_goals intro _ hl hu; dsimp at hl hu ⊢; linarith
  simp only [raw,hh,hv]

theorem clear_code (p : Complement) (h : clear p) :
    raw (X p) (Y p) (Z p) = ⟨1,1,1,1⟩ := by
  rcases h with ⟨h₀,hz|⟨a,b,c,d,e,f,g,h,i,j⟩⟩
  · exact high_code h₀ hz
  · simp [raw,jumps,horizontal,vertical,Step.jump,h₀,a,b,c,d,e,f,g,h,i,j]

theorem code_two : raw 55 0 (-7) = ⟨gen 2,gen 2,1,1⟩ := by
  norm_num [raw,jumps,horizontal,vertical,Step.jump]

theorem code_six : raw 0 5 10 = ⟨1,1,(gen 6)⁻¹,(gen 6)⁻¹⟩ := by
  norm_num [raw,jumps,horizontal,vertical,Step.jump]

end
end WildKnot.Clasp.Wall
