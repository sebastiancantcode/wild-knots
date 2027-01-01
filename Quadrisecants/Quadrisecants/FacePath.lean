import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.ProjIcc

/-! Continuous arguments along paths and uniqueness of their differences
on preconnected sets. -/

namespace Quadrisecants.Face

open Set

theorem path_lift {p : ℝ → ℂ} {a b : ℝ} (hc : ContinuousOn p (Icc a b))
    (hn : ∀ t ∈ Icc a b, ‖p t‖ = 1) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧
      ∀ t ∈ Icc a b, Complex.exp (f t * Complex.I) = p t := by
  by_cases hab : a ≤ b
  · let q := projIcc a b hab
    have cp : Continuous (fun t => p (q t)) :=
      hc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun t => (q t).property)
    let P : C(ℝ,Circle) := ⟨fun t => ⟨p (q t),mem_sphere_zero_iff_norm.mpr
      (hn _ (q t).property)⟩,cp.subtype_mk _⟩
    obtain ⟨θ,hθ⟩ := Circle.exp_surjective (P a)
    obtain ⟨f,⟨_,hf⟩,_⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts P a θ hθ
    refine ⟨f,f.continuous.continuousOn,?_⟩
    intro t ht
    have e : Complex.exp (f t * Complex.I) = p (projIcc a b hab t) :=
      congrArg (fun z : Circle => (z : ℂ)) (congrFun hf t)
    rwa [projIcc_of_mem hab ht] at e
  · exact ⟨fun _ => 0,continuousOn_const,fun _ ht => (hab (ht.1.trans ht.2)).elim⟩

theorem path_unique {S : Type*} [TopologicalSpace S] {A : Set S}
    (ha : IsPreconnected A) {f g : S → ℝ} (hf : ContinuousOn f A) (hg : ContinuousOn g A)
    (he : ∀ t ∈ A, Complex.exp (f t * Complex.I) = Complex.exp (g t * Complex.I)) :
    ∀ x ∈ A, ∀ y ∈ A, f x - g x = f y - g y := by
  have one (t : S) (ht : t ∈ A) : Circle.exp (f t - g t) = 1 := by
    have eq : Circle.exp (f t) = Circle.exp (g t) := Subtype.ext (he t ht)
    rw [Circle.exp_sub,eq,div_self']
  exact fun _ hx _ hy => Circle.isCoveringMap_exp.constOn_of_comp ha (hf.sub hg)
    (fun x hx' y hy' => (one x hx').trans (one y hy').symm) hx hy

end Quadrisecants.Face
