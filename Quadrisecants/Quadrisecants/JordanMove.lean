import Quadrisecants.JordanHomotopy
import Quadrisecants.InversionChart
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# A path joining the two poles cuts the angular coordinate

In a chart with the starting point at zero and the endpoint at infinity,
a path between the poles gives a homotopy on its complement from the
coordinate to a nonzero constant. Reverse the homotopy to lift the phase.
-/

namespace Quadrisecants.Jordan

open Set NormedSpace

private theorem unwind {X : Type*} [TopologicalSpace X]
    (H : unitInterval × X → ℂ) (hc : Continuous H) (hn : ∀ x, H x ≠ 0)
    {z : ℂ} (hz : z ≠ 0) (h1 : ∀ x, H (1,x) = z) :
    ∃ f : X → ℝ, Continuous f ∧
      ∀ x, Complex.exp (f x * Complex.I) = NormedSpace.normalize (H (0,x)) := by
  let p := fun y : unitInterval × X => H (unitInterval.symm y.1, y.2)
  have cp : Continuous p := hc.comp (by fun_prop : Continuous
    (fun y : unitInterval × X => (unitInterval.symm y.1,y.2)))
  have np : ∀ y, p y ≠ 0 := fun y => hn _
  have cn : Continuous (fun y => NormedSpace.normalize (p y)) :=
    (cp.norm.inv₀ fun y => norm_ne_zero_iff.mpr (np y)).smul cp
  let P : C(unitInterval × X, Circle) :=
    ⟨fun y => ⟨NormedSpace.normalize (p y),mem_sphere_zero_iff_norm.mpr
      (norm_normalize (np y))⟩, cn.subtype_mk _⟩
  let w : Circle := ⟨NormedSpace.normalize z,mem_sphere_zero_iff_norm.mpr (norm_normalize hz)⟩
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective w
  let f₀ : C(X, ℝ) := .const X θ
  have h₀ (x : X) : P (0, x) = Circle.exp (f₀ x) := by
    change P (0,x) = Circle.exp θ
    rw [hθ]
    apply Subtype.ext
    change NormedSpace.normalize (H (unitInterval.symm 0,x)) = NormedSpace.normalize z
    rw [unitInterval.symm_zero,h1]
  let L := Circle.isCoveringMap_exp.liftHomotopy P f₀ h₀
  refine ⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro x
  have h := congrArg (fun z : Circle => (z : ℂ))
    (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts P f₀ h₀) (1, x))
  change Complex.exp (L (1,x) * Complex.I) =
    NormedSpace.normalize (H (unitInterval.symm 1,x)) at h
  rwa [unitInterval.symm_one] at h

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S] {v w : S}

theorem cut_lift (hvw : v ≠ w) (e : ({w}ᶜ : Set S) ≃ₜ ℂ)
    (he : e ⟨v,hvw⟩ = 0) (σ : S → ℂ) (hs : ∀ x : S, ∀ hx : x ≠ w, σ x = e ⟨x,hx⟩)
    (p : Path v w) (x₀ : S) (hx₀ : x₀ ∉ range p) :
    ∃ f : S → ℝ, ContinuousOn f (range p)ᶜ ∧
      ∀ x ∈ (range p)ᶜ, Complex.exp (f x * Complex.I) = NormedSpace.normalize (σ x) := by
  classical
  have hw : x₀ ≠ w := fun h => hx₀ (h.symm ▸ p.target_mem_range)
  obtain ⟨j,jw,hj⟩ := Face.inversion_chart hw e
  obtain ⟨H,hc,hn,h0,h1⟩ := path_of_poles hvw e he σ hs p x₀ hx₀ j jw (by
    intro x hxw hx
    rw [hs x hxw,hs x₀ hw]
    exact hj x hxw hx)
  have nz : σ x₀ ≠ 0 := (h1 ⟨x₀,hx₀⟩).symm ▸ hn (1,⟨x₀,hx₀⟩)
  obtain ⟨g,cg,eg⟩ := unwind H hc hn nz h1
  let f : S → ℝ := fun x => if hx : x ∈ (range p)ᶜ then g ⟨x,hx⟩ else 0
  refine ⟨f,continuousOn_iff_continuous_domRestrict.mpr ?_,?_⟩
  · apply cg.congr
    intro x
    change g x = f x
    unfold f
    rw [dite_eq_left x.property]
  · intro x hx
    simpa only [f,dite_eq_left hx,h0] using eg ⟨x,hx⟩

end Quadrisecants.Jordan
