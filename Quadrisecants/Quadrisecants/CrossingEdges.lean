import Quadrisecants.Universal

namespace Quadrisecants.Face

open Set NormedSpace

private theorem unit_edge {I : Set ℝ} {f : ℝ → ℂ} (hc : ContinuousOn f I)
    (hn : ∀ t ∈ I, f t ≠ 0) :
    ContinuousOn (fun t => NormedSpace.normalize (f t)) I ∧
      ∀ t ∈ I, ‖NormedSpace.normalize (f t)‖ = 1 :=
  ⟨(hc.norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hn t ht)).smul hc,
    fun t ht => norm_normalize (hn t ht)⟩

/-- All coincidences lie strictly inside the rectangle, so its four
closed edges carry continuous circle-valued phases. -/
theorem Crossing.edges {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {B : ℝ} (c : Crossing γ B) :
    let P := phase c.σ (c.σ ∘ c.k) ∘ c.k
    (ContinuousOn (fun x => P x c.u) (Icc c.a c.b) ∧
      ∀ x ∈ Icc c.a c.b, ‖P x c.u‖ = 1) ∧
    (ContinuousOn (fun x => P x c.v) (Icc c.a c.b) ∧
      ∀ x ∈ Icc c.a c.b, ‖P x c.v‖ = 1) ∧
    (ContinuousOn (P c.a) (Icc c.u c.v) ∧
      ∀ t ∈ Icc c.u c.v, ‖P c.a t‖ = 1) ∧
    (ContinuousOn (P c.b) (Icc c.u c.v) ∧
      ∀ t ∈ Icc c.u c.v, ‖P c.b t‖ = 1) := by
  let q := c.σ ∘ c.k
  have cl : ContinuousOn q (Icc c.a c.b) :=
    (c.plane.cont c.off).comp (c.ck.mono c.left) (fun x hx => .inl ⟨x, hx, rfl⟩)
  have cr : ContinuousOn q (Icc c.u c.v) :=
    (c.plane.cont c.off).comp (c.ck.mono c.right) (fun t ht => .inr ⟨t, ht, rfl⟩)
  have interior (x) (hx : x ∈ Icc c.a c.b) (t) (ht : t ∈ Icc c.u c.v)
      (h : q x - q t = 0) : x ∈ Ioo c.a c.b ∧ t ∈ Ioo c.u c.v := by
    have hz := c.data.inside
    rw [← c.data.chart_eq] at hz
    exact hz (a := (x, t)) ⟨⟨hx, ht⟩, sub_eq_zero.mpr (sub_eq_zero.mp h).symm⟩
  have horizontal (t) (ht : t ∈ Icc c.u c.v) (hn : t ∉ Ioo c.u c.v) :=
    unit_edge (f := fun x => q x - q t) (cl.sub continuousOn_const)
      (fun x hx h => hn (interior x hx t ht h).2)
  have vertical (x) (hx : x ∈ Icc c.a c.b) (hn : x ∉ Ioo c.a c.b) :=
    unit_edge (f := fun t => q x - q t) (continuousOn_const.sub cr)
      (fun t ht h => hn (interior x hx t ht h).1)
  exact ⟨horizontal _ (left_mem_Icc.mpr c.uv.le) (by simp),
    horizontal _ (right_mem_Icc.mpr c.uv.le) (by simp),
    vertical _ (left_mem_Icc.mpr c.ab.le) (by simp),
    vertical _ (right_mem_Icc.mpr c.ab.le) (by simp)⟩

end Quadrisecants.Face
