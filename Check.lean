import Simple.Components

open Cardinal Topology

example : #(ZerothHomotopy
    {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
      IsEmbedding f}) = 𝔠 :=
  WildKnot.cardinal_path_components_embeddings_circle_sphere

example : ¬ PathConnectedSpace
    {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
      IsEmbedding f} :=
  WildKnot.Simple.not_pathConnectedSpace_embeddings_circle_sphere

#print WildKnot.cardinal_path_components_embeddings_circle_sphere
#print WildKnot.Simple.not_pathConnectedSpace_embeddings_circle_sphere
#print axioms WildKnot.cardinal_path_components_embeddings_circle_sphere
#print axioms WildKnot.Simple.not_pathConnectedSpace_embeddings_circle_sphere
#print axioms WildKnot.Track.local_equivalence
#print axioms WildKnot.Simple.tube_vanish
#print axioms WildKnot.Simple.invariant
#print axioms WildKnot.Simple.branches
