import Product

/-!
Restate the results in Mathlib terms to check the intended domains and topology.
The type of embeddings inherits the compact-open topology from continuous maps.
The ambient Euclidean space for an n-sphere has dimension n + 1.
-/

open Cardinal Topology

-- Main theorem. The chart uses ℂ × ℝ for Euclidean three-space.
example {k : ℕ} {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [PathConnectedSpace F] [TopologicalSpace.SeparableSpace F]
    {j : (ℂ × ℝ) × F → Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 4))) 1}
    (hj : IsOpenEmbedding j) :
    #(ZerothHomotopy
      {f : C(Circle × F, Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 4))) 1) //
        Topology.IsEmbedding f}) = 𝔠 :=
  WildKnot.cardinal_path_components_embeddings_product_of_open hj

-- Closed connected topological manifolds.
example {k : ℕ} {F : Type} [TopologicalSpace F] [T2Space F] [CompactSpace F]
    [ConnectedSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin k)) F]
    {j : ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) × F →
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 4))) 1} (hj : IsEmbedding j) :
    #(ZerothHomotopy
      {f : C(Circle × F, Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 4))) 1) //
        Topology.IsEmbedding f}) = 𝔠 :=
  WildKnot.cardinal_path_components_embeddings_circle_prod_sphere hj

-- Rolfsen's question. The corollaries use the product theorem with F = Unit.
example : #(ZerothHomotopy
    {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
      Topology.IsEmbedding f}) = 𝔠 :=
  WildKnot.Rolfsen.cardinal_path_components_embeddings_circle_sphere

example : ¬ PathConnectedSpace
    {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
      Topology.IsEmbedding f} :=
  WildKnot.Rolfsen.not_pathConnectedSpace_embeddings_circle_sphere

-- A second example with F = Circle.
example : #(ZerothHomotopy
    {f : C(Circle × Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) //
      Topology.IsEmbedding f}) = 𝔠 :=
  WildKnot.cardinal_path_components_embeddings_torus_four_sphere

#check WildKnot.cardinal_path_components_embeddings_product_of_open
#check WildKnot.cardinal_path_components_embeddings_circle_prod_sphere
#check WildKnot.Rolfsen.cardinal_path_components_embeddings_circle_sphere
#check WildKnot.Rolfsen.not_pathConnectedSpace_embeddings_circle_sphere
#check WildKnot.cardinal_path_components_embeddings_torus_four_sphere
