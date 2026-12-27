module

public import Product.Components

@[expose] public section

/-!
# Topological embeddings of the torus in the four-sphere

Polar coordinates in the second complex plane identify the required
open product with ℂ × (ℂ ∖ {0}). Stereographic inclusion then gives
the product chart in the four-sphere.
-/

namespace WildKnot
open Topology Cardinal
noncomputable section

namespace Torus

def polar (p : (ℂ × ℝ) × Circle) : ℂ × ℂ :=
  (p.1.1, Real.exp p.1.2 • (p.2 : ℂ))

theorem polar_injective : Function.Injective polar := by
  rintro ⟨⟨z,s⟩,u⟩ ⟨⟨w,t⟩,v⟩ h
  obtain ⟨rfl,he⟩ := Prod.mk.inj h
  have hs := congrArg norm he
  simp only [norm_smul,Circle.norm_coe,mul_one,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)] at hs
  obtain rfl := Real.exp_injective hs
  have : u = v := Subtype.ext (smul_right_injective ℂ (Real.exp_ne_zero s) he)
  rw [this]

theorem polar_open : IsOpenEmbedding polar := by
  let : ChartedSpace ((ℂ × ℝ) × EuclideanSpace ℝ (Fin 1)) ((ℂ × ℝ) × Circle) :=
    inferInstanceAs (ChartedSpace (ModelProd (ℂ × ℝ) (EuclideanSpace ℝ (Fin 1)))
      ((ℂ × ℝ) × Circle))
  have h : Continuous polar := by unfold polar; fun_prop
  apply h.isOpenEmbedding_of_injective (E := (ℂ × ℝ) × EuclideanSpace ℝ (Fin 1))
    (F := ℂ × ℂ) polar_injective
  simp [Module.finrank_prod, Complex.finrank_real_complex]

end Torus

/-- There are exactly continuum many path components of the compact-open
space of topological embeddings of the two-torus in the four-sphere. -/
theorem cardinal_path_components_embeddings_torus_four_sphere :
    #(ZerothHomotopy
      {f : C(Circle × Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) //
        Topology.IsEmbedding f}) = 𝔠 := by
  let e : (ℂ × ℂ) ≃L[ℝ] Poles.E 1 :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [Poles.E,Module.finrank_prod,Complex.finrank_real_complex])
  obtain ⟨p⟩ := (inferInstance : Nonempty (Poles.Sphere 1))
  exact cardinal_path_components_embeddings_product_of_open
    ((Poles.includeAt_open p).comp (e.toHomeomorph.isOpenEmbedding.comp Torus.polar_open))

end
end WildKnot
