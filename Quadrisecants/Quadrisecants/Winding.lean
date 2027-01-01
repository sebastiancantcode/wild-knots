import Quadrisecants.ArgumentChange
import Quadrisecants.CrossingEdges

/-!
# Integer winding of an angular crossing

Start both routes at the lower left corner. Their terminal angles
differ by an integral number of full turns. They agree exactly when
the four lifts fit around the boundary.
-/

namespace Quadrisecants.Face

open Set Real

variable {P : ℝ → ℝ → ℂ} {a b u v : ℝ}

theorem integral_turn (ab : a ≤ b) (uv : u ≤ v)
    (hB : Edge (fun x => P x u) a b) (hT : Edge (fun x => P x v) a b)
    (hL : Edge (P a) u v) (hR : Edge (P b) u v) :
    (∃ n : ℤ, turn P a b u v = n * (2 * π)) ∧
      (BoundaryLift P a b u v ↔ turn P a b u v = 0) := by
  obtain ⟨B,hb⟩ := hB.lift
  obtain ⟨L,hl,la⟩ := hL.attach uv (B a) (hb.2 a (left_mem_Icc.mpr ab))
  obtain ⟨R,hr,rb⟩ := hR.attach uv (B b) (hb.2 b (right_mem_Icc.mpr ab))
  obtain ⟨T,ht,ta⟩ := hT.attach ab (L v) (hl.2 v (right_mem_Icc.mpr uv))
  have eq : turn P a b u v = R v - T b := by
    rw [turn, hb.change ab, hr.change uv, ht.change ab, hl.change uv, la, rb, ta]
    ring
  have loop : Circle.exp (R v) = Circle.exp (T b) := by
    apply Subtype.ext
    exact (hr.2 v (right_mem_Icc.mpr uv)).trans (ht.2 b (right_mem_Icc.mpr ab)).symm
  refine ⟨Circle.exp_eq_one.mp ?_, fun h => h.turn_zero ab uv, fun hz =>
    ⟨B,T,L,R,hb.1,ht.1,hl.1,hr.1,hb.2,ht.2,hl.2,hr.2,la.symm,rb.symm,ta,?_⟩⟩
  · rw [eq, Circle.exp_sub, loop, div_self']
  · exact (sub_eq_zero.mp (eq.symm.trans hz)).symm

/-- A crossing has a well-defined, nonzero, signed integer winding.
Positive orientation traverses the bottom edge from left to right. -/
theorem Crossing.winding {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {B : ℝ} (c : Crossing γ B) :
    ∃! n : ℤ, n ≠ 0 ∧ turn (phase c.σ (c.σ ∘ c.k) ∘ c.k) c.a c.b c.u c.v =
      n * (2 * π) := by
  obtain ⟨hb,ht,hl,hr⟩ := c.edges
  obtain ⟨⟨n,hn⟩,iff⟩ := integral_turn (P := phase c.σ (c.σ ∘ c.k) ∘ c.k)
    c.ab.le c.uv.le hb ht hl hr
  refine ⟨n,⟨?_,hn⟩,fun m hm => ?_⟩
  · intro he
    apply c.obstructed
    exact iff.mpr (by rw [hn, he, Int.cast_zero, zero_mul])
  · exact Int.cast_injective (α := ℝ)
      (mul_right_cancel₀ two_pi_pos.ne' (hm.2.symm.trans hn))

end Quadrisecants.Face

