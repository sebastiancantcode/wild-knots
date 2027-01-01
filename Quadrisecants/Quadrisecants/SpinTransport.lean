import Quadrisecants.SpinMatrix
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UnitInterval

/-! Existence of a nonvanishing section is locally constant in continuous
families over a compact base. No choice of local eigenvectors is needed. -/

namespace Quadrisecants.Spin

open Set Metric Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X]

def Section (f : X → ℂ × ℝ) : Prop :=
  ∃ w : X → ℂ × ℂ, Continuous w ∧
    ∀ x, w x ≠ 0 ∧ project (f x) (w x) = (2 * radius (f x) : ℝ) • w x

theorem constant_section {v : ℂ × ℝ} (hv : v ≠ 0) : Section (fun _ : X => v) := by
  obtain ⟨w, hw⟩ := exists_vector hv
  exact ⟨fun _ => project v w, continuous_const, fun _ => ⟨hw, square v w⟩⟩

private def good (u v : ℂ × ℝ) (w : ℂ × ℂ) : Prop :=
  project u w ≠ (2 * radius u : ℝ) • w ∨ project v w ≠ 0

private theorem open_good {u v : X → ℂ × ℝ} {w : X → ℂ × ℂ}
    (hu : Continuous u) (hv : Continuous v) (hw : Continuous w) :
    IsOpen {x | good (u x) (v x) (w x)} :=
  (isOpen_ne_fun (cont.comp (hu.prodMk hw))
    ((continuous_const.mul (radius_cont.comp hu)).smul hw)).union
    (isOpen_ne_fun (cont.comp (hv.prodMk hw)) continuous_const)

private theorem diag_good {u : ℂ × ℝ} (hu : u ≠ 0) {w : ℂ × ℂ} (hw : ‖w‖ = 1) :
    good u u w := by
  refine or_iff_not_imp_left.mpr fun he => ?_
  rw [not_not.mp he]
  exact smul_ne_zero (mul_pos two_pos (positive hu)).ne' (norm_pos_iff.mp (hw.symm ▸ one_pos))

private theorem projected {u v : ℂ × ℝ} (h : ∀ w : ℂ × ℂ, ‖w‖ = 1 → good u v w)
    {w : ℂ × ℂ} (hw : w ≠ 0) (he : project u w = (2 * radius u : ℝ) • w) :
    project v w ≠ 0 := by
  have hp := norm_pos_iff.mpr hw
  have hn : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  rcases h _ hn with hbad | hgood
  · exact (hbad (by rw [linear, he, smul_comm])).elim
  · intro hz
    exact hgood (by rw [linear, hz, smul_zero])

private theorem cont_project {v : X → ℂ × ℝ} {w : X → ℂ × ℂ} (hv : Continuous v)
    (hw : Continuous w) : Continuous (fun x => project (v x) (w x)) := by
  simpa only [Function.comp_def, Function.uncurry] using cont.comp (hv.prodMk hw)

private theorem project_section {u v : X → ℂ × ℝ} (hv : Continuous v)
    (h : ∀ (x : X) (w : ℂ × ℂ), ‖w‖ = 1 → good (u x) (v x) w) : Section u → Section v := by
  rintro ⟨w, hw, he⟩
  have hc : Continuous (fun x => project (v x) (w x)) := cont_project hv hw
  exact ⟨fun x => project (v x) (w x), hc, fun x =>
    ⟨projected (u := u x) (v := v x) (w := w x) (h x) (he x).1 (he x).2, square (v x) (w x)⟩⟩

variable [CompactSpace X] {Y : Type*} [TopologicalSpace Y]

/-- Near the diagonal the second matrix carries sections of the first
to sections. Compactness is used only on the base times the unit sphere. -/
private theorem nearby {f : X × Y → ℂ × ℝ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) (t : Y) :
    ∀ᶠ p : Y × Y in 𝓝 (t,t), Section (fun x => f (x,p.1)) → Section (fun x => f (x,p.2)) := by
  let O := {z : (Y × Y) × (X × (ℂ × ℂ)) |
    good (f (z.2.1,z.1.1)) (f (z.2.1,z.1.2)) z.2.2}
  have ho : IsOpen O := open_good
    (hf.comp (continuous_snd.fst.prodMk continuous_fst.fst))
    (hf.comp (continuous_snd.fst.prodMk continuous_fst.snd)) continuous_snd.snd
  have sub : {(t,t)} ×ˢ ((univ : Set X) ×ˢ sphere (0 : ℂ × ℂ) 1) ⊆ O := by
    rintro ⟨p, x, w⟩ ⟨(rfl : p = (t,t)), _, hw⟩
    exact diag_good (hn (x,t)) (mem_sphere_zero_iff_norm.mp hw)
  obtain ⟨U,V,hU,_,ht,hV,hUV⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_univ.prod (isCompact_sphere _ _)) ho sub
  filter_upwards [hU.mem_nhds (ht (mem_singleton _))] with p hp
  refine project_section (u := fun x => f (x,p.1)) (v := fun x => f (x,p.2))
    (hf.comp (continuous_id.prodMk continuous_const)) ?_
  intro x w hw
  change (p,x,w) ∈ O
  exact hUV ⟨hp, hV ⟨mem_univ x, mem_sphere_zero_iff_norm.mpr hw⟩⟩

theorem section_locally_constant {f : X × Y → ℂ × ℝ} (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    IsLocallyConstant (fun t => Section (fun x => f (x,t))) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
  have h := nearby hf hn t
  have h₁ : Continuous (fun s : Y => (s,t)) := continuous_id.prodMk continuous_const
  have h₂ : Continuous (fun s : Y => (t,s)) := continuous_const.prodMk continuous_id
  filter_upwards [(h₁.tendsto t).eventually h, (h₂.tendsto t).eventually h] with s hs ht
  exact propext ⟨hs, ht⟩

theorem transport (f : X × unitInterval → ℂ × ℝ) (hf : Continuous f) (hn : ∀ x, f x ≠ 0) :
    Section (fun x => f (x,0)) ↔ Section (fun x => f (x,1)) :=
  Iff.of_eq ((section_locally_constant hf hn).apply_eq_of_preconnectedSpace 0 1)

end Quadrisecants.Spin
