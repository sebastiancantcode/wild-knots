module

public import WildKnot.EuclideanKnot
public import WildKnot.PathAvoid

@[expose] public section

/-!
# Path connectedness of the complement of a circle in Euclidean three-space

Transport the planar slicing result from the product model to Euclidean coordinates.
No local flatness is required.
-/

namespace WildKnot.EuclideanAvoid
open Set Topology EuclideanKnot

/-- The complement of every topologically embedded circle in three-space is path connected. -/
theorem complement (f : C(Circle, EuclideanSpace ℝ (Fin 3))) (hf : IsEmbedding f) :
    IsPathConnected (range f)ᶜ := by
  have h := PathAvoid.pathConnected_delete (coordinates.symm.isEmbedding.comp hf)
    isOpen_univ isConnected_univ
  rw [← compl_eq_univ_sdiff] at h
  have h' := h.image coordinates.continuous
  rw [coordinates.image_compl, ← range_comp, ← Function.comp_assoc] at h'
  simpa using h'

end WildKnot.EuclideanAvoid
