import Quadrisecants.LiftedSplitTwistCut
import Quadrisecants.GridSpaceFace

/-!
# Finite cubical cuts inside a compact set

Take all closed cells contained in the compact set. Connectivity of
the exterior gives dual connectivity through omitted faces. The mesh
can be chosen so that every included cube belongs to a single side.
-/

namespace Quadrisecants.LiftedSplit.Grid
open Set Twist
noncomputable section

def region (n : ℕ) (K : Set Space) : Region where
  faces := {f | cell n f.2 ∩ cell n (below f) ⊆ K}
  cubes := {p | cell n p ⊆ K}
  sides _ h := h.elim (fun e => inter_subset_left.trans e) (fun e => inter_subset_right.trans e)

variable {K U V : Set Space}

theorem finite_region (hk : IsCompact K) (n : ℕ) : Finite (region n K).cubes := by
  have h : (region n K).cubes.Finite := by
    apply (cells_finite hk n).subset
    intro p hp
    obtain ⟨x,hx⟩ := cell_nonempty n p
    exact ⟨x,hx,hp hx⟩
  exact h

theorem connected_region (hc : IsPreconnected Kᶜ) (n : ℕ) :
    ConnectedOutside (faces (region n K)) (cubes (region n K)) := by
  let F := faces (region n K)
  have outside (p : Cube) (hp : p ∉ range (cubes (region n K))) :
      (cell n p ∩ Kᶜ).Nonempty := by
    by_contra hn
    apply hp
    have h : cell n p ⊆ K := by
      intro x hx
      exact by_contra fun he => hn ⟨x,hx,he⟩
    exact ⟨⟨p,h⟩,rfl⟩
  let v : Cube → Set Cube := fun p => {q | Relation.ReflTransGen (Step F) q p}
  have localEq (f : Face) (hf : (Kᶜ ∩ (cell n f.2 ∩ cell n (below f))).Nonempty) :
      v f.2 = v (below f) := by
    obtain ⟨x,hx,hxf⟩ := hf
    have miss : f ∉ range F := by
      rintro ⟨a,rfl⟩
      exact hx (a.property hxf)
    ext q
    exact ⟨fun h => Relation.ReflTransGen.tail h ⟨f,miss,Or.inl ⟨rfl,rfl⟩⟩,
      fun h => Relation.ReflTransGen.tail h ⟨f,miss,Or.inr ⟨rfl,rfl⟩⟩⟩
  intro p hp q hq
  have eq := cubes_eq_of_preconnected localEq hc (outside p hp) (outside q hq)
  change p ∈ v q
  rw [← eq]
  exact Relation.ReflTransGen.refl

def regionSide (n : ℕ) (K U : Set Space) : Set (region n K).faces :=
  {f | cell n f.val.2 ∩ cell n (below f.val) ⊆ U}

theorem onSide_of_cell {n : ℕ} {c : (region n K).cubes} (h : cell n c.val ⊆ U) :
    OnSide (region n K) c (regionSide n K U) := by
  intro f hf
  change cell n f.val.2 ∩ cell n (below f.val) ⊆ U
  rcases hf with e|e
  · exact inter_subset_left.trans (by rwa [e])
  · exact inter_subset_right.trans (by rwa [e])

theorem region_split (hk : IsCompact K) (ou : IsOpen U) (ov : IsOpen V) (sub : K ⊆ U ∪ V) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ c, OnSide (region n K) c (regionSide n K U) ∨
      OnSide (region n K) c (regionSide n K V) := by
  obtain ⟨N,hN⟩ := cell_fine hk ou ov sub
  refine ⟨N, fun n hn c => ?_⟩
  obtain ⟨x,hx⟩ := cell_nonempty n c.val
  exact (hN n hn c.val ⟨x,hx,c.property hx⟩).imp onSide_of_cell onSide_of_cell

end
end Quadrisecants.LiftedSplit.Grid
