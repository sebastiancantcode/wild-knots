import Quadrisecants.ArgumentLift
import Quadrisecants.HalfPlane
import Mathlib.Tactic.Linarith

/-!
# A zero forced by the turn along the edge of a square

The three sides in the right half-plane compute the difference of the
lifted arguments at the left corners. Computing it on the fourth side
using the arguments of the negatives differs by a full turn.
-/

namespace Quadrisecants.Slit

open Set

theorem boundary_turn {f : ℝ × ℝ → ℂ}
    (hc : ContinuousOn f (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hleft : ∀ t ∈ Icc (0 : ℝ) 1, (f (0,t)).re ≤ 0)
    (htop : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (f (s,1)).re)
    (hright : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (f (1,t)).re)
    (hbottom : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ (f (s,0)).re)
    (hneg : (f (0,0)).im < 0) (hpos : 0 < (f (0,1)).im) :
    ∃ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, f x = 0 := by
  by_contra hn
  obtain ⟨θ,hθ,he⟩ := lift_argument hc (fun x hx h => hn ⟨x,hx,h⟩)
  have h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have side (γ : ℝ → ℝ × ℝ) (hγ : Continuous γ)
      (hm : MapsTo γ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1))
      (hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (f (γ t)).re) :
      θ (γ 1) - θ (γ 0) = (f (γ 1)).arg - (f (γ 0)).arg :=
    halfplane (f := f ∘ γ) (θ := θ ∘ γ)
      (hc.comp hγ.continuousOn hm) (hθ.comp hγ.continuousOn hm)
      hr (fun t ht => he (γ t) (hm ht)) 1 h₁ 0 h₀
  have hb := side (fun s => (s,0)) (continuous_id.prodMk continuous_const)
    (fun _ hs => ⟨hs,h₀⟩) hbottom
  have hr := side (fun t => (1,t)) (continuous_const.prodMk continuous_id)
    (fun _ ht => ⟨h₁,ht⟩) hright
  have ht := side (fun s => (s,1)) (continuous_id.prodMk continuous_const)
    (fun _ hs => ⟨hs,h₁⟩) htop
  have hthree : θ (0,1) - θ (0,0) = (f (0,1)).arg - (f (0,0)).arg := by
    linarith only [hb,hr,ht]
  have hm : MapsTo (fun t : ℝ => ((0 : ℝ),t)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) :=
    fun _ ht => ⟨h₀,ht⟩
  have hγ : Continuous (fun t : ℝ => ((0 : ℝ),t)) :=
    continuous_const.prodMk continuous_id
  have hl : θ (0,1) - θ (0,0) = (-f (0,1)).arg - (-f (0,0)).arg :=
    left_halfplane (f := fun t => f (0,t)) (θ := fun t => θ (0,t))
      (hc.comp hγ.continuousOn hm) (hθ.comp hγ.continuousOn hm)
      hleft (fun t h => he (0,t) ⟨h₀,h⟩) 1 h₁ 0 h₀
  rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos hpos,
    Complex.arg_neg_eq_arg_add_pi_of_im_neg hneg] at hl
  linarith only [hl,hthree,Real.pi_pos]

end Quadrisecants.Slit
