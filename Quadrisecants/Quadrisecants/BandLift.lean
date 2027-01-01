import Quadrisecants.ArgumentChange

/-! A continuous phase between two ordered graphs has zero boundary turn. -/

namespace Quadrisecants.Face

open Set

def band (a b : ℝ) (g h : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Icc a b ∧ z.2 ∈ Icc (g z.1) (h z.1)}

noncomputable def bandTurn (P : ℝ → ℝ → ℂ) (a b : ℝ) (g h : ℝ → ℝ) : ℝ :=
  changeArg (fun x => P x (g x)) a b + changeArg (P b) (g b) (h b) -
    changeArg (fun x => P x (h x)) a b - changeArg (P a) (g a) (h a)

variable {P : ℝ → ℝ → ℂ} {a b : ℝ} {g h : ℝ → ℝ}

/-- Clamp the horizontal coordinate first, then clamp the vertical one
in the resulting fiber. This works even where the graphs coincide. -/
theorem band_lift (ab : a ≤ b) (cg : Continuous g) (ch : Continuous h)
    (gh : ∀ x ∈ Icc a b, g x ≤ h x)
    (cp : ContinuousOn (Function.uncurry P) (band a b g h))
    (np : ∀ z ∈ band a b g h, ‖P z.1 z.2‖ = 1) :
    ∃ f : ℝ × ℝ → ℝ, Continuous f ∧
      ∀ z ∈ band a b g h, Complex.exp (f z * Complex.I) = P z.1 z.2 := by
  let q := fun z : ℝ × ℝ => max a (min b z.1)
  let r := fun z : ℝ × ℝ => (q z, max (g (q z)) (min (h (q z)) z.2))
  have cq : Continuous q := continuous_const.max (continuous_const.min continuous_fst)
  have cr : Continuous r := cq.prodMk ((cg.comp cq).max ((ch.comp cq).min continuous_snd))
  have hr (z) : r z ∈ band a b g h := by
    have hq : q z ∈ Icc a b := ⟨le_max_left _ _, max_le ab (min_le_left _ _)⟩
    exact ⟨hq, le_max_left _ _, max_le (gh _ hq) (min_le_left _ _)⟩
  have fix (z) (hz : z ∈ band a b g h) : r z = z := by
    have e : q z = z.1 := by rw [show q z = max a (min b z.1) from rfl,
      min_eq_right hz.1.2, max_eq_right hz.1.1]
    unfold r
    rw [e, min_eq_right hz.2.2, max_eq_right hz.2.1]
  let F : C(ℝ × ℝ, Circle) :=
    ⟨fun z => ⟨P (r z).1 (r z).2, mem_sphere_zero_iff_norm.mpr (np _ (hr z))⟩,
      (cp.comp_continuous cr hr).subtype_mk _⟩
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (F 0)
  obtain ⟨f, ⟨_, hf⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts F 0 θ hθ
  refine ⟨f, f.continuous, ?_⟩
  intro z hz
  have he : Complex.exp (f z * Complex.I) = P (r z).1 (r z).2 :=
    congrArg (fun w : Circle => (w : ℂ)) (congrFun hf z)
  rwa [fix z hz] at he

/-- A single argument on the band supplies compatible lifts on the four edges. -/
theorem bandTurn_zero (ab : a ≤ b) (cg : Continuous g) (ch : Continuous h)
    (gh : ∀ x ∈ Icc a b, g x ≤ h x)
    (cp : ContinuousOn (Function.uncurry P) (band a b g h))
    (np : ∀ z ∈ band a b g h, ‖P z.1 z.2‖ = 1) :
    bandTurn P a b g h = 0 := by
  obtain ⟨f, cf, hf⟩ := band_lift ab cg ch gh cp np
  have lower : Lifts (fun x => P x (g x)) a b (fun x => f (x, g x)) :=
    ⟨(cf.comp (continuous_id.prodMk cg)).continuousOn,
      fun x hx => hf (x, g x) ⟨hx, left_mem_Icc.mpr (gh x hx)⟩⟩
  have upper : Lifts (fun x => P x (h x)) a b (fun x => f (x, h x)) :=
    ⟨(cf.comp (continuous_id.prodMk ch)).continuousOn,
      fun x hx => hf (x, h x) ⟨hx, right_mem_Icc.mpr (gh x hx)⟩⟩
  have side (x) (hx : x ∈ Icc a b) : Lifts (P x) (g x) (h x) (fun y => f (x, y)) :=
    ⟨(cf.comp (continuous_const.prodMk continuous_id)).continuousOn,
      fun y hy => hf (x, y) ⟨hx, hy⟩⟩
  have ha := left_mem_Icc.mpr ab
  have hb := right_mem_Icc.mpr ab
  rw [bandTurn, lower.change ab, upper.change ab,
    (side b hb).change (gh b hb), (side a ha).change (gh a ha)]
  ring

end Quadrisecants.Face
