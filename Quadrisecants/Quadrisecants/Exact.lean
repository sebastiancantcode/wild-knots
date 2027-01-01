import Quadrisecants.Exhaustion
import Quadrisecants.Horizontal

/-!
# Exactly two alternating lines

The object counted is the set of points of the supporting line in ℝ³.
The curve is defined by real polynomials restricted to the unit circle.
-/
namespace Quadrisecants.LineModel
open Quadrisecants.Torus

theorem not_level (L : Line) : ¬ level L := by
  rintro ⟨a,b,c,d,s,t,ha,hb,hc,hd,had,hbc,_,hzab,hzac,hzad,hs,hst,ht,
          hxb,hyb,hxc,hyc,halt,_⟩
  have hf := Horizontal.horizontal (a := a) (b := b) (c := c) (d := d)
    (s := s) (t := t) ha hb hc hd had hbc hzab hzac hzad hs hst ht hxb hyb hxc hyc
  exact (not_lt_of_ge hf) halt.2

/-- Each alternating line is nonhorizontal and the intersection heights
are exactly four distinct reals. Each height on such a line specifies
a single point. -/
theorem alternating_four_hits {L : Line} (h : alternatingLine L) :
    ∃ u v w r : ℝ, L = graph u v w r ∧
      ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧
        ∀ t, Hit u v w r t ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
  obtain ⟨u,v,w,r,hr,he⟩ := h.resolve_right (not_level L)
  exact ⟨u,v,w,r,he,exact_heights hr⟩

/-- An unconditional classification for the coordinate model.
The two lines are x = C, y = M z and x = -C, y = -M z. -/
theorem classification :
    ∃ C M : ℝ, 0 < C ∧ ∀ L : Line, alternatingLine L ↔
      L = graph C 0 0 M ∨ L = graph (-C) (-0) (-0) (-M) := by
  obtain ⟨C,M,hC,hm⟩ := positive_example
  refine ⟨C,M,hC,fun L => ⟨fun h => ?_,fun h => ?_⟩⟩
  · obtain ⟨u,v,w,r,hr,he⟩ := h.resolve_right (not_level L)
    rcases nonhorizontal_unique (four_heights hr) (four_heights hm) with
      ⟨hu,hv,hw,hR⟩ | ⟨hu,hv,hw,hR⟩
    · left; rw [he,hu,hv,hw,hR]
    · right; rw [he,hu,hv,hw,hR]
  · rcases h with e | e
    · exact .inl ⟨C,0,0,M,hm,e⟩
    · exact .inl ⟨-C,-0,-0,-M,rotate hm,e⟩

/-- There are exactly two distinct point sets supporting alternating
quadrisecants of the analytic torus curve. -/
theorem exactly_two :
    ∃ L₁ L₂ : Line, L₁ ≠ L₂ ∧ ∀ L, alternatingLine L ↔ L = L₁ ∨ L = L₂ := by
  obtain ⟨C,M,hC,h⟩ := classification
  exact ⟨_,_,distinct_graphs hC M,h⟩

theorem no_three {L₁ L₂ L₃ : Line}
    (h₁ : alternatingLine L₁) (h₂ : alternatingLine L₂) (h₃ : alternatingLine L₃) :
    L₁ = L₂ ∨ L₁ = L₃ ∨ L₂ = L₃ := by
  obtain ⟨a,b,_,h⟩ := exactly_two
  rcases (h L₁).mp h₁ with e₁|e₁ <;>
    rcases (h L₂).mp h₂ with e₂|e₂ <;>
    rcases (h L₃).mp h₃ with e₃|e₃ <;> simp [e₁,e₂,e₃]

end Quadrisecants.LineModel

