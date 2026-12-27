module

public import Product.Smooth
public import Product.APoles
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/-!
# A Euclidean chart containing the entire open product

The open product is noncompact, so its image misses a point of the
compact sphere. Stereographic projection from that point places the
given open embedding in one Euclidean chart.
-/

namespace WildKnot.DiskChart
open Set Topology
open WildKnot.Poles (E chart includeAt includeAt_open)
noncomputable section

variable {k : ℕ} {F : Type} [TopologicalSpace F]

/-- The product chart factors through a single open Euclidean chart of the sphere. -/
theorem factor [Nonempty F] (d : C((ℂ × ℝ) × F,Sphere k)) (hd : IsOpenEmbedding d) :
    ∃ (i : C(E k,Sphere k)) (e : C((ℂ × ℝ) × F,E k)),
      IsOpenEmbedding i ∧ IsOpenEmbedding e ∧ i.comp e = d := by
  have hp : ∃ p, p ∉ range d := by
    by_contra! hall
    let u : ((ℂ × ℝ) × F) ≃ₜ Sphere k :=
      hd.isEmbedding.toHomeomorph.trans ((Homeomorph.setCongr (eq_univ_of_forall hall)).trans
        (Homeomorph.Set.univ _))
    exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ((ℂ × ℝ) × F)))
      u.symm.compactSpace
  obtain ⟨p,hp⟩ := hp
  have miss (x) : d x ≠ p := fun h => hp ⟨x,h⟩
  let e : C((ℂ × ℝ) × F,E k) := ⟨fun x => chart p ⟨d x,miss x⟩,
    (chart p).continuous.comp (d.continuous.subtype_mk miss)⟩
  have eq : (includeAt p).comp e = d := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun z : {y : Sphere k // y ≠ p} => z.val)
      ((chart p).symm_apply_apply ⟨d x,miss x⟩)
  refine ⟨includeAt p,e,includeAt_open p,(includeAt_open p).of_comp e ?_,eq⟩
  change IsOpenEmbedding ((includeAt p).comp e)
  rw [eq]
  exact hd

/-- The properties of the factor used to compare homology and bound cardinality. -/
theorem factor_properties (k : ℕ) (F : Type) [TopologicalSpace F] [CompactSpace F]
    [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin k)) F] :
    PathConnectedSpace F ∧ TopologicalSpace.SeparableSpace F := by
  let : LocallyPathConnectedSpace F :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) F
  let : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin k)) F
  exact ⟨PathConnectedSpace.of_locallyPathConnectedSpace,inferInstance⟩

end
end WildKnot.DiskChart
