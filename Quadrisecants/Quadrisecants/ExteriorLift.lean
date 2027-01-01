import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

namespace Quadrisecants.Face

open Set NormedSpace

/-- Lift the ratio to the starting direction, which is identically one
at time zero even when the initial directions have no global argument. -/
private theorem homotopy_increment {A : Type*} [TopologicalSpace A]
    (p : unitInterval × A → ℂ) (hc : Continuous p) (hn : ∀ x, p x ≠ 0) :
    ∃ f : A → ℝ, Continuous f ∧ ∀ x, Complex.exp (f x * Complex.I) =
      NormedSpace.normalize (p (1, x)) / NormedSpace.normalize (p (0, x)) := by
  have cn : Continuous (fun x => NormedSpace.normalize (p x)) :=
    (hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hc
  let P : unitInterval × A → Circle :=
    fun x => ⟨NormedSpace.normalize (p x), mem_sphere_zero_iff_norm.mpr (norm_normalize (hn x))⟩
  have cp : Continuous P := cn.subtype_mk _
  let H : C(unitInterval × A, Circle) :=
    ⟨fun x => P x / P (0, x.2), cp.div' (cp.comp (continuous_const.prodMk continuous_snd))⟩
  let f₀ : C(A, ℝ) := .const A 0
  have h₀ (x : A) : H (0, x) = Circle.exp (f₀ x) := by
    change P (0, x) / P (0, x) = Circle.exp 0
    rw [div_self', Circle.exp_zero]
  let L := Circle.isCoveringMap_exp.liftHomotopy H f₀ h₀
  refine ⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro x
  exact congrArg (fun z : Circle => (z : ℂ))
    (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H f₀ h₀) (1, x))

/-- The angular increment along the path varies continuously with the
exterior point and the terminal time. No compactness of `K` is needed. -/
theorem exterior_increment {Z : Type*} [TopologicalSpace Z] {K : Set Z}
    {β : ℝ → ℂ} {σ : Z → ℂ} {u v : ℝ} (_huv : u ≤ v)
    (hb : ContinuousOn β (Icc u v)) (hs : ContinuousOn σ K)
    (hn : ∀ z ∈ K, ∀ t ∈ Icc u v, σ z ≠ β t) :
    ∃ F : Z × ℝ → ℝ, ContinuousOn F (K ×ˢ Icc u v) ∧
      ∀ z ∈ K, ∀ t ∈ Icc u v, Complex.exp (F (z, t) * Complex.I) =
        NormedSpace.normalize (σ z - β t) / NormedSpace.normalize (σ z - β u) := by
  classical
  let D := K ×ˢ Icc u v
  let r := fun x : unitInterval × D => u + (x.1 : ℝ) * (x.2.val.2 - u)
  have cr : Continuous r := continuous_const.add
    (continuous_fst.subtype_val.mul (continuous_snd.subtype_val.snd.sub continuous_const))
  have hr (x : unitInterval × D) : r x ∈ Icc u v := by
    have ht := sub_nonneg.mpr x.2.property.2.1
    refine ⟨le_add_of_nonneg_right (mul_nonneg x.1.property.1 ht), ?_⟩
    exact (add_le_add_right (mul_le_of_le_one_left ht x.1.property.2) u).trans
      (by rw [add_sub_cancel]; exact x.2.property.2.2)
  let p := fun x : unitInterval × D => σ x.2.val.1 - β (r x)
  have cp : Continuous p :=
    (hs.comp_continuous continuous_snd.subtype_val.fst (fun x => x.2.property.1)).sub
      (hb.comp_continuous cr hr)
  obtain ⟨f, cf, hf⟩ := homotopy_increment p cp
    (fun x => sub_ne_zero.mpr (hn _ x.2.property.1 _ (hr x)))
  let F := fun x => if h : x ∈ D then f ⟨x, h⟩ else 0
  have hF (x) (hx : x ∈ D) : F x = f ⟨x, hx⟩ := by simp [F, hx]
  refine ⟨F, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · have he : D.domRestrict F = f := funext fun x => hF x x.2
    exact he.symm ▸ cf
  · intro z hz t ht
    rw [hF _ ⟨hz, ht⟩]
    simpa [p, r] using hf ⟨(z, t), hz, ht⟩

end Quadrisecants.Face
