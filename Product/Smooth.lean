module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# From a closed disk neighborhood to an open product chart

A continuous injection of the closed three-ball times a boundaryless
topological k-manifold into the (k+3)-sphere suffices. Restrict to the
interior in the disk direction and apply invariance of domain. In
particular, the smooth embedding hypothesis implies this conclusion
by forgetting smoothness.
-/

namespace WildKnot.DiskChart
open Metric Set Topology
noncomputable section

abbrev Disk := ↥(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
abbrev Sphere (k : ℕ) := ↥(sphere (0 : EuclideanSpace ℝ (Fin (k+4))) 1)

/-- Identify the three-space in the construction with the open unit ball. -/
def interiorChart : (ℂ × ℝ) ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  let e : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self,
        finrank_euclideanSpace_fin])
  e.toHomeomorph.trans Homeomorph.unitBall

def interior : C(ℂ × ℝ,Disk) :=
  (ContinuousMap.inclusion ball_subset_closedBall).comp interiorChart.toContinuousMap

theorem interior_injective : Function.Injective interior := by
  intro x y h
  exact interiorChart.injective (Subtype.ext (congrArg (fun z : Disk => z.val) h))

variable {k : ℕ} {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin k)) F]

def restrict (j : C(Disk × F,Sphere k)) : C((ℂ × ℝ) × F,Sphere k) :=
  j.comp (interior.prodMap (ContinuousMap.id F))

/-- Restriction to the open product chart is an open embedding. -/
theorem restrict_open (j : C(Disk × F,Sphere k)) (hj : Function.Injective j) :
    IsOpenEmbedding (restrict j) := by
  let : ChartedSpace ((ℂ × ℝ) × EuclideanSpace ℝ (Fin k)) ((ℂ × ℝ) × F) :=
    inferInstanceAs (ChartedSpace (ModelProd (ℂ × ℝ) (EuclideanSpace ℝ (Fin k))) ((ℂ × ℝ) × F))
  apply (restrict j).continuous.isOpenEmbedding_of_injective
    (E := (ℂ × ℝ) × EuclideanSpace ℝ (Fin k))
    (F := EuclideanSpace ℝ (Fin (k+3)))
  · intro x y h
    have e : (interior x.1,x.2) = (interior y.1,y.2) := hj h
    exact Prod.ext (interior_injective (Prod.mk.inj e).1) (Prod.mk.inj e).2
  · rw [Module.finrank_prod,Module.finrank_prod,Complex.finrank_real_complex,
      Module.finrank_self,finrank_euclideanSpace_fin,finrank_euclideanSpace_fin]
    omega

/-- A closed product embedding, in particular the underlying topological
embedding of any smooth product embedding, gives the required open chart. -/
theorem of_embedding {j : Disk × F → Sphere k} (hj : IsEmbedding j) :
    ∃ e : C((ℂ × ℝ) × F,Sphere k), IsOpenEmbedding e :=
  ⟨_,restrict_open ⟨j,hj.continuous⟩ hj.injective⟩

end
end WildKnot.DiskChart
