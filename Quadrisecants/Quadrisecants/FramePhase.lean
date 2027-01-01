import Mathlib.Analysis.Normed.Module.Normalize
import Quadrisecants.SpinFrame
import Quadrisecants.ArgumentChange
import Quadrisecants.TurnNeg

/-! The change of phase between two continuous frames. -/

namespace Quadrisecants.Spin
open Set Face
noncomputable section

abbrev Vec := ℂ × ℂ
abbrev Point := ℂ × ℝ

def phase (w z : Vec) : ℂ := NormedSpace.normalize (ratio w z)

private theorem unit_mul (a b : ℂ) :
    NormedSpace.normalize (a * b) = NormedSpace.normalize a * NormedSpace.normalize b := by
  change ‖a * b‖⁻¹ • (a * b) = (‖a‖⁻¹ • a) * (‖b‖⁻¹ • b)
  rw [norm_mul,mul_inv,Complex.real_smul,Complex.real_smul,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem phase_mul {v : Point} {w z u : Vec} (hv : v ≠ 0)
    (hw : Frame v w) (hz : Frame v z) (hu : Frame v u) :
    phase w z * phase z u = phase w u := by
  rw [phase,phase,phase,← unit_mul,ratio_mul hv hw hz hu]

variable {X : Type*} [TopologicalSpace X] {S : Set X} {v : X → Point} {w z u : X → Vec}

structure FieldOn (v : X → Point) (w : X → Vec) (S : Set X) : Prop where
  cont : ContinuousOn w S
  off : ∀ x ∈ S, v x ≠ 0
  frame : ∀ x ∈ S, Frame (v x) (w x)

theorem FieldOn.change (a : FieldOn v w S) (b : FieldOn v z S) :
    ContinuousOn (fun x => phase (w x) (z x)) S ∧ ∀ x ∈ S, ‖phase (w x) (z x)‖ = 1 := by
  have cn := ratio_continuousOn a.cont b.cont (fun x hx => (a.frame x hx).1)
  have ne (x) (hx : x ∈ S) := ratio_ne_zero (a.off _ hx) (a.frame _ hx) (b.frame _ hx)
  exact ⟨(cn.norm.inv₀ (fun x hx => norm_ne_zero_iff.mpr (ne x hx))).smul cn,
    fun x hx => NormedSpace.norm_normalize (ne x hx)⟩

theorem FieldOn.comp {Z : Type*} [TopologicalSpace Z] {D : Set Z} {f : Z → X}
    (h : FieldOn v w S) (c : Continuous f) (sub : MapsTo f D S) :
    FieldOn (v ∘ f) (w ∘ f) D :=
  ⟨h.cont.comp c.continuousOn sub,fun _ hx => h.off _ (sub hx),fun _ hx => h.frame _ (sub hx)⟩

variable {v : ℝ → Point} {w z u : ℝ → Vec} {a b c : ℝ}

def increment (w z : ℝ → Vec) (a b : ℝ) : ℝ :=
  changeArg (fun x => phase (w x) (z x)) a b

theorem increment_split (hw : FieldOn v w (Icc a b)) (hz : FieldOn v z (Icc a b))
    (hc : c ∈ Icc a b) :
    increment w z a b = increment w z a c + increment w z c b :=
  Edge.add (p := fun x => phase (w x) (z x)) (hw.change hz) hc

theorem increment_comp (hw : FieldOn v w (Icc a b)) (hz : FieldOn v z (Icc a b))
    (hu : FieldOn v u (Icc a b)) (ab : a ≤ b) :
    increment w z a b + increment z u a b = increment w u a b := by
  obtain ⟨f,hf⟩ := Edge.lift (p := fun x => phase (w x) (z x)) (hw.change hz)
  obtain ⟨g,hg⟩ := Edge.lift (p := fun x => phase (z x) (u x)) (hz.change hu)
  have h : Lifts (fun x => phase (w x) (u x)) a b (fun x => f x + g x) := by
    refine ⟨hf.1.add hg.1,?_⟩
    intro x hx
    rw [Complex.ofReal_add,add_mul,Complex.exp_add,hf.2 x hx,hg.2 x hx]
    exact phase_mul (hw.off x hx) (hw.frame _ hx) (hz.frame _ hx) (hu.frame _ hx)
  rw [increment,increment,increment,hf.change ab,hg.change ab,h.change ab]
  ring

end
end Quadrisecants.Spin
