import Quadrisecants.DiskCut
import Quadrisecants.SlitAngle
import Quadrisecants.BoundaryTurn

/-!
# Crossing the separator in the slit disk

The real part of the test map compares radii. The imaginary part
compares angles measured from the slit. Truncate the separator below
the minimum radius of the joining path, so both angles are continuous.
-/
namespace Quadrisecants.Slit
open Set

variable {ρ a b : ℝ} {A B : Set ℂ}

theorem Cut.cross (D : Cut ρ a b A B) (hp : 0 < ρ) (ha : 0 < a) (hb : b < 1)
    {β : ℝ → ℂ} (hc : ContinuousOn β (Icc 0 1))
    (h₀ : β 0 = polar ρ (0,a)) (h₁ : β 1 = polar ρ (0,b))
    (hβ : ∀ t ∈ Icc (0 : ℝ) 1, ‖β t‖ ≤ ρ ∧ β t ∉ ray) :
    ∃ u ∈ Ico (0 : ℝ) 1, ∃ v ∈ Icc (0 : ℝ) 1, D.g u = β v := by
  obtain ⟨r,hr,hs⟩ := shorten D.cont hc D.stop (fun t h => (hβ t h).2)
  let S := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let g (s : ℝ) := D.g (s*r)
  have hsr (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1) : s*r ∈ Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg h.1 hr.1, (mul_le_of_le_one_left hr.1 h.2).trans_lt hr.2⟩
  have hgc : ContinuousOn (fun x : ℝ × ℝ => g x.1) S :=
    D.cont.comp (continuous_fst.mul continuous_const).continuousOn
      (fun x hx => Ico_subset_Icc_self (hsr _ hx.1))
  have hbc : ContinuousOn (fun x : ℝ × ℝ => β x.2) S :=
    hc.comp continuous_snd.continuousOn (fun _ h => h.2)
  have hga : ContinuousOn (fun x : ℝ × ℝ => angle (g x.1)) S :=
    continuousOn_angle.comp hgc (fun _ h => D.slit _ (hsr _ h.1))
  have hba : ContinuousOn (fun x : ℝ × ℝ => angle (β x.2)) S :=
    continuousOn_angle.comp hbc (fun _ h => (hβ _ h.2).2)
  let f (x : ℝ × ℝ) : ℂ :=
    (↑(‖β x.2‖ - ‖g x.1‖) : ℂ) + ↑(angle (β x.2) - angle (g x.1)) * Complex.I
  have hf : ContinuousOn f S :=
    (Complex.continuous_ofReal.comp_continuousOn (hbc.norm.sub hgc.norm)).add
      ((Complex.continuous_ofReal.comp_continuousOn (hba.sub hga)).mul continuousOn_const)
  have hge : g 0 = polar ρ (0,D.t) := by simp [g,D.start]
  have hg (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1) : ‖g s‖ ≤ ρ := by
    obtain ⟨h₁',h₂'⟩ := hsr s h
    rcases h₁'.eq_or_lt with he|hl
    · rw [show g s = polar ρ (0,D.t) by unfold g; rw [← he,D.start],polar_front hp]
    exact (D.inside _ ⟨hl,h₂'⟩).le
  have hr' (s t : ℝ) : (f (s,t)).re = ‖β t‖ - ‖g s‖ := by simp [f]
  have hi' (s t : ℝ) : (f (s,t)).im = angle (β t) - angle (g s) := by simp [f]
  have ht : D.t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans D.lt,D.gt.trans hb⟩
  have hl (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : (f (0,t)).re ≤ 0 := by
    rw [hr',hge,polar_front hp]
    exact sub_nonpos.mpr (hβ t h).1
  obtain ⟨⟨s,t⟩,⟨hs',ht'⟩,eq⟩ := boundary_turn hf hl
    (fun s h => by rw [hr',h₁,polar_front hp]; exact sub_nonneg.mpr (hg s h))
    (fun t h => by rw [hr',show g 1 = D.g r by simp [g]]; exact sub_nonneg.mpr (hs t h))
    (fun s h => by rw [hr',h₀,polar_front hp]; exact sub_nonneg.mpr (hg s h))
    (by rw [hi',h₀,hge]; exact sub_neg.mpr (angle_strict hp ⟨ha,D.lt.trans ht.2⟩ ht D.lt))
    (by rw [hi',h₁,hge]; exact sub_pos.mpr (angle_strict hp ht ⟨ht.1.trans D.gt,hb⟩ D.gt))
  have hn := hr' s t
  have he := hi' s t
  rw [eq,Complex.zero_re] at hn
  rw [eq,Complex.zero_im] at he
  exact ⟨_,hsr s hs',t,ht',(recover (sub_eq_zero.mp hn.symm) (sub_eq_zero.mp he.symm)).symm⟩

end Quadrisecants.Slit
