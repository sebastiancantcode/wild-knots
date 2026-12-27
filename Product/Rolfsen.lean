module

public import Product.Components

@[expose] public section

/-!
# The circle in the three-sphere

Take the compact factor in the open product theorem to be a point.
Precomposition by the identification of the circle with its product
with a point gives a homeomorphism of compact-open embedding spaces.
-/

namespace WildKnot.Rolfsen
open Topology Cardinal
noncomputable section

private theorem change_source {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] (e : X ≃ₜ Y) :
    #(ZerothHomotopy {f : C(X,Z) // IsEmbedding f}) =
    #(ZerothHomotopy {f : C(Y,Z) // IsEmbedding f}) := by
  let h : {f : C(X,Z) // IsEmbedding f} ≃ₜ {f : C(Y,Z) // IsEmbedding f} :=
    (e.arrowCongr (Homeomorph.refl Z)).subtype (by
      intro f
      change IsEmbedding f ↔ IsEmbedding (f ∘ e.symm)
      refine ⟨fun hf => hf.comp e.symm.isEmbedding, fun hf => ?_⟩
      simpa only [Function.comp_assoc, Homeomorph.symm_comp_self, Function.comp_id]
        using hf.comp e.isEmbedding)
  exact mk_congr (Quotient.congr h.toEquiv (fun _ _ => h.joined_iff.symm))

/-- The compact-open space of topological embeddings of the circle in
the three-sphere has exactly continuum many path components. -/
theorem cardinal_path_components_embeddings_circle_sphere :
    #(ZerothHomotopy
      {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
        Topology.IsEmbedding f}) = 𝔠 := by
  let e : (ℂ × ℝ) ≃L[ℝ] Poles.E 0 :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [Poles.E, Module.finrank_prod, Complex.finrank_real_complex])
  obtain ⟨p⟩ := (inferInstance : Nonempty (Poles.Sphere 0))
  have hj := (Poles.includeAt_open p).comp (e.toHomeomorph.isOpenEmbedding.comp
    (Homeomorph.prodUnique (ℂ × ℝ) Unit).isOpenEmbedding)
  exact (change_source (Z := Poles.Sphere 0) (Homeomorph.prodUnique Circle Unit).symm).trans
    (cardinal_path_components_embeddings_product_of_open hj)

/-- In particular, isotopies through arbitrary topological embeddings
do not connect all knots in the three-sphere. -/
theorem not_pathConnectedSpace_embeddings_circle_sphere :
    ¬ PathConnectedSpace
      {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
        Topology.IsEmbedding f} := by
  intro h
  have h₁ : #(ZerothHomotopy
      {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
        Topology.IsEmbedding f}) ≤ 1 :=
    le_one_iff_subsingleton.mpr inferInstance
  rw [cardinal_path_components_embeddings_circle_sphere] at h₁
  exact (one_lt_aleph0.trans aleph0_lt_continuum).not_ge h₁

end
end WildKnot.Rolfsen
