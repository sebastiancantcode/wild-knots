import Quadrisecants.LineModel
import Quadrisecants.Torus

/-!
# Exhaustion of the hits on a nonhorizontal four-hit line
-/
namespace Quadrisecants.LineModel
open Quadrisecants.Torus

lemma toHit {u v w r : ℝ} {a : Param} (ha : unit a) (h : curve a ∈ graph u v w r) :
    Hit u v w r (z a) :=
  ⟨a.1, a.2, ha, rfl, h.1.symm, h.2.symm⟩

theorem four_heights {u v w r : ℝ} (h : rising u v w r) :
    HasFour (Hit u v w r) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd,_,h1,h2,h3,h4⟩ := h
  exact ⟨z a,z b,z c,z d,hab,hbc,hcd,toHit ha h1,toHit hb h2,toHit hc h3,toHit hd h4⟩

private theorem exhaust_quartic {A B C x₁ x₂ x₃ x₄ t : ℝ}
    (ha : 0 < A) (h12 : x₁ < x₂) (h23 : x₂ < x₃) (h34 : x₃ < x₄)
    (h1 : F A B C x₁ = 0) (h2 : F A B C x₂ = 0)
    (h3 : F A B C x₃ = 0) (h4 : F A B C x₄ = 0)
    (ht : F A B C t = 0) :
    t = x₁ ∨ t = x₂ ∨ t = x₃ ∨ t = x₄ := by
  by_contra! bad
  obtain ⟨e1,e2,e3,e4⟩ := bad
  have h13 := h12.trans h23
  have h24 := h23.trans h34
  have h14 := h13.trans h34
  let p := fun s : ℝ => A^2*(s^3+s^2*x₁+s*x₁^2+x₁^3) +
    2*A*B*(s^2+s*x₁+x₁^2) + (2*A*C+B^2+1)*(s+x₁)+2*B*C
  have hp (s : ℝ) (hs : F A B C s = 0) (hne : s ≠ x₁) : p s = 0 := by
    apply (mul_eq_zero.mp (show (s-x₁)*p s = 0 from ?_)).resolve_left (sub_ne_zero.mpr hne)
    unfold p
    unfold F Q at hs h1
    linear_combination hs - h1
  let q := fun s : ℝ => A^2*(s^2+s*x₂+x₂^2+(s+x₂)*x₁+x₁^2) +
    2*A*B*(s+x₂+x₁) + (2*A*C+B^2+1)
  have hq (s : ℝ) (hs : F A B C s = 0) (ne1 : s ≠ x₁) (ne2 : s ≠ x₂) : q s = 0 := by
    have h := hp s hs ne1
    have j := hp x₂ h2 h12.ne'
    apply (mul_eq_zero.mp (show (s-x₂)*q s = 0 from ?_)).resolve_left (sub_ne_zero.mpr ne2)
    unfold q
    unfold p at h j
    linear_combination h - j
  have hr (s : ℝ) (hs : F A B C s = 0) (ne1 : s ≠ x₁) (ne2 : s ≠ x₂) (ne3 : s ≠ x₃) :
      A^2*(s+x₃+x₂+x₁)+2*A*B = 0 := by
    have h := hq s hs ne1 ne2
    have j := hq x₃ h3 h13.ne' h23.ne'
    apply (mul_eq_zero.mp (show (s-x₃)*_ = 0 from ?_)).resolve_left (sub_ne_zero.mpr ne3)
    unfold q at h j
    linear_combination h - j
  have eq : A^2*(t-x₄) = 0 := by
    linear_combination (hr t ht e1 e2 e3) - (hr x₄ h4 h14.ne' h24.ne' h34.ne')
  exact mul_ne_zero (pow_ne_zero 2 ha.ne') (sub_ne_zero.mpr e4) eq

theorem exact_heights {u v w r : ℝ} (h : rising u v w r) :
    ∃ a b c d : ℝ, a < b ∧ b < c ∧ c < d ∧
      ∀ t, Hit u v w r t ↔ t = a ∨ t = b ∨ t = c ∨ t = d := by
  obtain ⟨a,b,c,d,hab,hbc,hcd,h1,h2,h3,h4⟩ := four_heights h
  let A := (1+v^2+r^2)/4
  let B := 2*(u*v+w*r)/4
  let C := (u^2+w^2-5)/4
  have ha : 0 < A := by unfold A; positivity
  have zero (t : ℝ) (ht : Hit u v w r t) : F A B C t = 0 :=
    (hit_equations ht (by unfold A; ring) (by unfold B; ring) (by unfold C; ring)).1
  refine ⟨a,b,c,d,hab,hbc,hcd,fun t => ⟨fun ht => ?_,fun ht => ?_⟩⟩
  · exact exhaust_quartic ha hab hbc hcd (zero a h1) (zero b h2) (zero c h3) (zero d h4) (zero t ht)
  · rcases ht with rfl|rfl|rfl|rfl
    · exact h1
    · exact h2
    · exact h3
    · exact h4

end Quadrisecants.LineModel

