module

public import Simple.Separation
public import WildKnot.SpherePassage
public import WildKnot.EmbeddingPaths

@[expose] public section

/-!
# The path components of the space of topological knots
-/

namespace WildKnot
open TauCeti Topology Cardinal
noncomputable section
local notation "S" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 : Type)
local notation "Knots" => {f : C(Circle,S) // IsEmbedding f}

namespace Simple

def includeBranch (a : Branch) : Knots :=
  ⟨SphereKnot.includeE.comp (EuclideanKnot.coordinates.toContinuousMap.comp a.knot),
    SphereKnot.includeE_embedding.comp (EuclideanKnot.coordinates.isEmbedding.comp a.embedding)⟩

/-- Stereographic inclusion reflects paths, even when the isotopy
itself meets the pole. -/
theorem reflect {a b : Branch} (h : Joined (includeBranch a) (includeBranch b)) :
    Isotopic a.knot b.knot := by
  obtain ⟨F⟩ := isotopic_def.mp ((SphereKnot.isotopic_include_iff _ _).mp
    ((joined_embeddings_iff_isotopic _ _).mp h))
  let e := EuclideanKnot.coordinates
  apply isotopic_def.mpr
  exact ⟨{
    toFun := fun p => e.symm (F p)
    continuous_toFun := e.symm.continuous.comp F.continuous
    map_zero_left := fun z =>
      (congrArg e.symm (F.map_zero_left z)).trans (e.symm_apply_apply _)
    map_one_left := fun z =>
      (congrArg e.symm (F.map_one_left z)).trans (e.symm_apply_apply _)
    prop' := fun t => e.symm.isEmbedding.comp (F.isEmbedding_apply t) }⟩

theorem continuum_lower : 𝔠 ≤ #(ZerothHomotopy Knots) := by
  obtain ⟨a,_,ha⟩ := branches
  let f := fun x => ZerothHomotopy.mk (includeBranch (a x))
  have inj : Function.Injective f :=
    fun x y h => ha x y (reflect (Quotient.exact h))
  simpa only [Words,mk_arrow,mk_bool,mk_nat,lift_id,two_power_aleph0]
    using mk_le_of_injective inj

/-- Values of the four coordinates on a countable dense set determine a map. -/
theorem continuum_upper : #(ZerothHomotopy Knots) ≤ 𝔠 := by
  obtain ⟨d,hd⟩ := TopologicalSpace.exists_dense_seq Circle
  let f : Knots → ℕ × Fin 4 → ℝ := fun K i => (K.val (d i.1)).val i.2
  have inj : Function.Injective f := by
    intro K L h
    apply Subtype.ext
    apply DFunLike.ext'
    apply hd.equalizer K.val.continuous L.val.continuous
    funext n
    exact Subtype.ext (PiLp.ext fun i => congrFun h (n,i))
  have he : #(ℕ × Fin 4) = ℵ₀ := mk_eq_aleph0 _
  refine (mk_le_of_surjective ZerothHomotopy.mk_surjective).trans
    ((mk_le_of_injective inj).trans ?_)
  rw [mk_arrow,mk_real,he,lift_id,lift_id,continuum_power_aleph0]

end Simple

/-- The compact-open space of all topological embeddings of the unit
circle in the unit three-sphere has exactly continuum many path components. -/
theorem cardinal_path_components_embeddings_circle_sphere :
    #(ZerothHomotopy
      {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
        Topology.IsEmbedding f}) = 𝔠 :=
  le_antisymm Simple.continuum_upper Simple.continuum_lower

/-- The original path-disconnectedness conclusion as a corollary. -/
theorem Simple.not_pathConnectedSpace_embeddings_circle_sphere :
    ¬ PathConnectedSpace
      {f : C(Circle, Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) //
        Topology.IsEmbedding f} := by
  intro h
  have h₁ : #(ZerothHomotopy Knots) ≤ 1 :=
    le_one_iff_subsingleton.mpr inferInstance
  rw [cardinal_path_components_embeddings_circle_sphere] at h₁
  exact (one_lt_aleph0.trans aleph0_lt_continuum).not_ge h₁

end
end WildKnot
