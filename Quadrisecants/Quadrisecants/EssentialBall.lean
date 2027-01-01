import Quadrisecants.StableValues
import Quadrisecants.WildPatch
import Quadrisecants.PatchCover

/-!
# Essential boundary maps on a ball of target values

The boundary is tested in the actual punctured ambient space. Any
nullhomotopy would give a section after composing with the detector.
-/

namespace Quadrisecants.Family
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K}

namespace Patch
variable (P : Patch w L U)

/-- The map on the boundary, with target the complement of y. -/
noncomputable def around (y : E) (hy : ∀ x, P.boundary x ≠ y) :
    C(↥(frontier P.solid), {z : E // z ≠ y}) :=
  ⟨fun x => ⟨P.boundary x,hy x⟩, P.continuous_boundary.subtype_mk _⟩

theorem essential_boundary :
    ∃ r > (0:ℝ), ∀ y ∈ ball 0 r, ∃ hy, ¬ (P.around y hy).Nullhomotopic := by
  let _ : CompactSpace (frontier P.solid) := isCompact_iff_compactSpace.mp P.compact_edge
  obtain ⟨r,χ,hr,cχ,hχ,far,obs⟩ := P.stable
  refine ⟨r,hr,?_⟩
  intro y hy
  have off (x) : P.boundary x ≠ y := fun e => far x (e.symm ▸ hy)
  have ne (z : {z : E // z ≠ y}) : χ (z.val - y) ≠ 0 :=
    fun h => z.property (sub_eq_zero.mp ((hχ _).mp h))
  let G : C({z : E // z ≠ y}, {v : ℂ × ℝ // v ≠ 0}) :=
    ⟨fun z => ⟨χ (z.val - y),ne z⟩,
      (cχ.comp (continuous_subtype_val.sub continuous_const)).subtype_mk _⟩
  refine ⟨off,fun n => ?_⟩
  exact Spin.not_nullhomotopic (G.comp (P.around y off)) (obs y hy) (n.comp_right G)

/-- Uniform conclusions on every smaller open target, using the full preimage. -/
structure BallData (r : ℝ) : Prop where
  pos : 0 < r
  essential : ∀ y ∈ ball 0 r, ∃ hy, ¬ (P.around y hy).Nullhomotopic
  fills : ∀ g : Base × ℝ → E, ContinuousOn g P.solid → EqOn g P.mapPoint (frontier P.solid) →
    ball 0 r ⊆ g '' P.solid
  proper : ∀ O ⊆ ball 0 r, IsOpen O →
    IsOpen (P.solid ∩ P.mapPoint ⁻¹' O) ∧ IsProperMap (restricted P.mapPoint P.solid O) ∧
    Function.Surjective (restricted P.mapPoint P.solid O)

theorem ball_data : ∃ r, P.BallData r := by
  obtain ⟨r,hr,bd,fill⟩ := P.essential
  obtain ⟨s,hs,ess⟩ := P.essential_boundary
  have sub : ball (0:E) (min r s) ⊆ ball 0 r := ball_subset_ball (min_le_left r s)
  refine ⟨min r s,lt_min hr hs,fun y hy => ess y (ball_subset_ball (min_le_right _ _) hy),
    fun g cg eg => sub.trans (fill g cg eg),?_⟩
  intro O ho openO
  refine ⟨isOpen_on_preimage P.cont openO (fun v hv h => bd v hv (sub (ho h))),
    proper_on_preimage P.compact P.cont,?_⟩
  intro y
  obtain ⟨x,hx,eq⟩ := fill P.mapPoint P.cont (fun _ _ => rfl) (sub (ho y.property))
  exact ⟨⟨x,hx,show P.mapPoint x ∈ O from eq.symm ▸ y.property⟩,Subtype.ext eq⟩

end Patch
end Quadrisecants.Family

