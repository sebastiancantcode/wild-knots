import Quadrisecants.EndCollarCut

/-!
# The final implication for a compact arc

The ambient space of the cuts is the standard three-sphere. The arc
is placed there in stereographic coordinates. Dense flat points
provide the cuts at all scales, including for the endpoints.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Wild Local
noncomputable section

abbrev AmbientSphere := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℝ → E} {a b : ℝ}

theorem spatial_embedding (hd : Module.finrank ℝ E = 3) :
    ∃ j : E → AmbientSphere, IsOpenEmbedding j := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let w : AmbientSphere := ⟨EuclideanSpace.single 0 1,by simp⟩
  let g := stereographic' 3 w
  let A : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (hd.trans finrank_euclideanSpace_fin.symm)
  let chart := ((Homeomorph.setCongr (stereographic'_source w).symm).trans
    g.toHomeomorphSourceTarget).trans ((Homeomorph.setCongr (stereographic'_target w)).trans
      ((Homeomorph.Set.univ _).trans A.symm.toHomeomorph))
  exact ⟨_,isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    chart.symm.isOpenEmbedding⟩

def DenseFlat (f : ℝ → E) (a b : ℝ) : Prop :=
  ∀ u v : ℝ, a ≤ u → v ≤ b → u < v → ∃ t ∈ Ioo u v, FlatAt (f '' Icc a b) (f t)

theorem DenseFlat.charts {Y : Type*} [MetricSpace Y] {j : E → Y}
    (dense : DenseFlat f a b) (hd : Module.finrank ℝ E = 3) (emb : IsOpenEmbedding j) :
    DenseCharts (j ∘ f) a b := by
  intro u v au vb uv
  obtain ⟨t,ht,flat⟩ := dense u v au vb uv
  have sub := Icc_subset_Icc au vb
  have hp : f t ∈ f '' Icc a b := mem_image_of_mem _ (sub (Ioo_subset_Icc_self ht))
  refine ⟨t,ht,?_⟩
  have code := (normal_of_flat hd hp flat).embed emb
  rw [image_image] at code
  exact code

theorem flat_of_dense (hd : Module.finrank ℝ E = 3) (cannon : CannonCriterion E)
    (compactify : CompactifyCuts AmbientSphere)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (dense : DenseFlat f a b)
    (regions : ∀ p ∈ f '' Icc a b, ¬ FlatAt (f '' Icc a b) p → FiniteAt (f '' Icc a b) p) :
    ∀ t ∈ Ioo a b, FlatAt (f '' Icc a b) (f t) := by
  obtain ⟨j,emb⟩ := spatial_embedding hd
  refine flat_of_cuts hd cannon hab hf hi emb regions ?_
  rintro _ ⟨t,ht,rfl⟩ ε hε
  rw [image_image]
  exact admitsCut_of_dense compactify hab (emb.continuous.comp_continuousOn hf)
    (emb.injective.injOn.comp hi (mapsTo_univ _ _)) (dense.charts hd emb) ht
      (emb.isOpenMap _ isOpen_ball) (mem_image_of_mem _ (mem_ball_self hε))

end
end Quadrisecants.EndCollar
