module

public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import Mathlib.Topology.Connected.PathConnected

@[expose] public section

/-!
# Isotopies and paths in the space of embeddings

The ambient mapping space is the usual compact-open continuous map
space. The set of topological embeddings has its inherited topology.
-/

namespace WildKnot
open Set Topology unitInterval TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [LocallyCompactSpace X]

/-- The compact-open path formulation of isotopy through embeddings. -/
theorem isotopic_iff_joinedIn {f g : C(X,Y)} :
    Isotopic f g ↔ JoinedIn {u : C(X,Y) | IsEmbedding u} f g := by
  rw [isotopic_def]
  constructor
  · rintro ⟨F⟩
    exact ⟨⟨F.toHomotopy.curry,F.toHomotopy.curry_zero,F.toHomotopy.curry_one⟩,F.prop'⟩
  · rintro ⟨γ,hγ⟩
    exact ⟨{
      toFun := fun p => γ p.1 p.2
      continuous_toFun := (γ.continuous.comp continuous_fst).eval continuous_snd
      map_zero_left := fun x => congrArg (fun u : C(X,Y) => u x) γ.source
      map_one_left := fun x => congrArg (fun u : C(X,Y) => u x) γ.target
      prop' := hγ }⟩

/-- Equivalently one can work with embeddings as points of a subtype. -/
theorem joined_embeddings_iff_isotopic (f g : {u : C(X,Y) // IsEmbedding u}) :
    Joined f g ↔ Isotopic f.val g.val :=
  (joinedIn_iff_joined (F := {u : C(X,Y) | IsEmbedding u}) f.property g.property).symm.trans
    isotopic_iff_joinedIn.symm

end WildKnot
