import Quadrisecants.BoxLift
import Mathlib.Tactic.Ring

/-! Changes of argument on paths and additive boundary turns. -/

namespace Quadrisecants.Face
open Set
noncomputable section
open scoped Classical

def Edge (p : ℝ → ℂ) (a b : ℝ) : Prop :=
  ContinuousOn p (Icc a b) ∧ ∀ x ∈ Icc a b, ‖p x‖ = 1

def Lifts (p : ℝ → ℂ) (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc a b) ∧ ∀ x ∈ Icc a b, Complex.exp (f x * Complex.I) = p x

def changeArg (p : ℝ → ℂ) (a b : ℝ) : ℝ :=
  if h : ∃ f, Lifts p a b f then h.choose b - h.choose a else 0

variable {p : ℝ → ℂ} {a b c u v : ℝ} {f : ℝ → ℝ}

theorem Lifts.change (h : Lifts p a b f) (ab : a ≤ b) :
    changeArg p a b = f b - f a := by
  have ex : ∃ g, Lifts p a b g := ⟨f,h⟩
  rw [changeArg, dite_eq_left ex]
  have k := ex.choose_spec
  have eq := path_unique isPreconnected_Icc k.1 h.1
    (fun t ht => (k.2 t ht).trans (h.2 t ht).symm)
    a (left_mem_Icc.mpr ab) b (right_mem_Icc.mpr ab)
  linarith

theorem Edge.lift (h : Edge p a b) : ∃ f, Lifts p a b f := path_lift h.1 h.2

theorem Edge.attach (h : Edge p a b) (ab : a ≤ b)
    (z : ℝ) (hz : Complex.exp (z * Complex.I) = p a) :
    ∃ f, Lifts p a b f ∧ f a = z := by
  obtain ⟨f,cf,ef⟩ := h.lift
  refine ⟨fun x => f x + (z - f a), ⟨cf.add continuousOn_const, ?_⟩, by simp⟩
  intro x hx
  simp only [Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul, Complex.exp_add,
    Complex.exp_sub, hz, ef x hx, ef a (left_mem_Icc.mpr ab)]
  have hn : p a ≠ 0 := hz ▸ Complex.exp_ne_zero _
  rw [div_self hn, mul_one]

theorem Edge.add (h : Edge p a b) (hc : c ∈ Icc a b) :
    changeArg p a b = changeArg p a c + changeArg p c b := by
  obtain ⟨f,hf⟩ := h.lift
  have sub {x y : ℝ} (hs : Icc x y ⊆ Icc a b) : Lifts p x y f :=
    ⟨hf.1.mono hs, fun t ht => hf.2 t (hs ht)⟩
  rw [hf.change (hc.1.trans hc.2), (sub (Icc_subset_Icc_right hc.2)).change hc.1,
    (sub (Icc_subset_Icc_left hc.1)).change hc.2]
  ring

def turn (P : ℝ → ℝ → ℂ) (a b u v : ℝ) : ℝ :=
  changeArg (fun x => P x u) a b + changeArg (P b) u v -
    changeArg (fun x => P x v) a b - changeArg (P a) u v

variable {P : ℝ → ℝ → ℂ}

theorem turn_vertical (hc : c ∈ Icc a b)
    (hB : Edge (fun x => P x u) a b) (hT : Edge (fun x => P x v) a b) :
    turn P a b u v = turn P a c u v + turn P c b u v := by
  unfold turn
  rw [hB.add hc, hT.add hc]
  ring

theorem turn_horizontal (hc : c ∈ Icc u v) (hL : Edge (P a) u v) (hR : Edge (P b) u v) :
    turn P a b u v = turn P a b u c + turn P a b c v := by
  unfold turn
  rw [hL.add hc, hR.add hc]
  ring

theorem BoundaryLift.turn_zero (h : BoundaryLift P a b u v) (ab : a ≤ b) (uv : u ≤ v) :
    turn P a b u v = 0 := by
  obtain ⟨B,T,L,R,cB,cT,cL,cR,eB,eT,eL,eR,ba,bb,ta,tb⟩ := h
  rw [turn, Lifts.change (f := B) ⟨cB,eB⟩ ab, Lifts.change (f := T) ⟨cT,eT⟩ ab,
    Lifts.change (f := L) ⟨cL,eL⟩ uv, Lifts.change (f := R) ⟨cR,eR⟩ uv, ba,bb,ta,tb]
  ring

end
end Quadrisecants.Face

