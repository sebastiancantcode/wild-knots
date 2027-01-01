import Quadrisecants.BandLift
import Quadrisecants.StripTurn
import Quadrisecants.PhaseDomain

/-! Removing the two zero-free bands above and below a graph neighborhood. -/

namespace Quadrisecants.Face

open Set Angular

theorem bandTurn_split {P : ℝ → ℝ → ℂ} {l r : ℝ} {g h : ℝ → ℝ}
    (f : ℝ → ℝ) (hl : f l ∈ Icc (g l) (h l)) (hr : f r ∈ Icc (g r) (h r))
    (el : Edge (P l) (g l) (h l)) (er : Edge (P r) (g r) (h r)) :
    bandTurn P l r g h = bandTurn P l r g f + bandTurn P l r f h := by
  unfold bandTurn
  rw [el.add hl, er.add hr]
  ring

namespace Crossing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ} (c : Crossing γ B)

theorem middle_turn {l r : ℝ} (al : c.a ≤ l) (lr : l ≤ r) (rb : r ≤ c.b)
    (hl : l ∈ c.clearColumns) (hr : r ∈ c.clearColumns)
    {g h : ℝ → ℝ} (cg : Continuous g) (ch : Continuous h)
    (hg : ∀ x ∈ Icc l r, c.u ≤ g x) (gh : ∀ x ∈ Icc l r, g x ≤ h x)
    (hh : ∀ x ∈ Icc l r, h x ≤ c.v)
    (hz : ∀ z ∈ zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v),
      z.1 ∈ Icc l r → z.2 ∈ Ioo (g z.1) (h z.1)) :
    turn c.directions l r c.u c.v = bandTurn c.directions l r g h := by
  have sub : Icc l r ⊆ Icc c.a c.b := Icc_subset_Icc al rb
  have low : bandTurn c.directions l r (fun _ => c.u) g = 0 := by
    have s : band l r (fun _ => c.u) g ⊆ Icc c.a c.b ×ˢ Icc c.u c.v :=
      fun z e => ⟨sub e.1,e.2.1,e.2.2.trans ((gh _ e.1).trans (hh _ e.1))⟩
    have hp := c.phase_on s (fun z e ez => (hz z ez e.1).1.not_ge e.2.2)
    exact bandTurn_zero lr continuous_const cg hg hp.1 hp.2
  have high : bandTurn c.directions l r h (fun _ => c.v) = 0 := by
    have s : band l r h (fun _ => c.v) ⊆ Icc c.a c.b ×ˢ Icc c.u c.v :=
      fun z e => ⟨sub e.1, (hg _ e.1).trans ((gh _ e.1).trans e.2.1),e.2.2⟩
    have hp := c.phase_on s (fun z e ez => (hz z ez e.1).2.not_ge e.2.1)
    exact bandTurn_zero lr ch continuous_const hh hp.1 hp.2
  have ml := left_mem_Icc.mpr lr
  have mr := right_mem_Icc.mpr lr
  have el : Edge (c.directions l) c.u c.v := c.vertical (sub ml) hl
  have er : Edge (c.directions r) c.u c.v := c.vertical (sub mr) hr
  change bandTurn c.directions l r (fun _ => c.u) (fun _ => c.v) = _
  rw [bandTurn_split (P := c.directions) (l := l) (r := r)
    (g := fun _ => c.u) (h := fun _ => c.v) g ⟨hg l ml,(gh l ml).trans (hh l ml)⟩
    ⟨hg r mr,(gh r mr).trans (hh r mr)⟩ el er, low, zero_add,
    bandTurn_split (P := c.directions) (l := l) (r := r) (g := g) (h := fun _ => c.v)
      h ⟨gh l ml,hh l ml⟩ ⟨gh r mr,hh r mr⟩
      (el.restrict (Icc_subset_Icc_left (hg l ml)))
      (er.restrict (Icc_subset_Icc_left (hg r mr))), high, add_zero]

end Crossing
end Quadrisecants.Face

