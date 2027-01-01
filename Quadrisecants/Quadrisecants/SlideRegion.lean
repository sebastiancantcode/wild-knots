import Quadrisecants.SlidePatch

/-! Opposite contractions on the actual open preimage of an inner box.
The first target deletes just the chosen tail. The other deletes the
entire arc. -/

namespace Quadrisecants
open Set Slides
noncomputable section

namespace Slides
variable {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T]

def ContractsAfter {f : X → Y} (hf : Continuous f) (e : C(Y,Z)) (D : Set X) : Prop :=
  (e.comp (⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩ : C(D,Y))).Nullhomotopic

def Opposite {f : X → Y} (hf : Continuous f) (e : C(Y,Z)) (r : C(Y,T)) (W : Set Y) : Prop :=
  ∃ D L : Set X, IsOpen D ∧ IsOpen L ∧ (∀ x, x ∈ D ∨ x ∈ L) ∧
    f ⁻¹' W ⊆ D ∧ ContractsAfter hf e D ∧ ContractsAfter hf r L

end Slides

namespace Family.Patch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U O : Set E} {w : Window K} (P : Patch w L U)

theorem continuous_restriction (O : Set E) : Continuous (restricted P.mapPoint P.solid O) :=
  (proper_on_preimage P.compact P.cont).continuous

theorem after_inclusion {V : Set E} (e : O ⊆ V) {D : Set (P.Domain O)}
    (h : ContractsOn P.unitBox (P.units O) D V) :
    ContractsAfter (P.continuous_restriction O) (ContinuousMap.inclusion e) D := by
  obtain ⟨m, hm, hn⟩ := h
  have eq : (ContinuousMap.inclusion e).comp
      (⟨restricted P.mapPoint P.solid O ∘ Subtype.val,
        (P.continuous_restriction O).comp continuous_subtype_val⟩ : C(D,O)) = m := by
    ext x
    exact (P.units_spec x.val).symm.trans (hm x).symm
  rwa [ContractsAfter, eq]

/-- Geometric data for one tail. The level function is linear and
its two cap values are ordered on each column. -/
structure Cut (O : Set E) where
  J : Set E
  closed : IsClosed J
  sub : J ⊆ L
  side : Side
  z : E →ₗ[ℝ] ℝ
  a : ℝ
  order : ∀ i : P.R.base, z (P.mapPoint (i.val,-P.η)) ≤ z (P.mapPoint (i.val,P.η))
  inward : ∀ x ∈ O, side.inward a (z x)
  cap : ∀ i, side.inward a (z (P.unitBox (i,side.cap)))

namespace Cut
variable {P} (C : P.Cut O)

def target : Set E := inwardRegion C.side C.z C.a U \ C.J

theorem subset (e : O ⊆ U \ L) : O ⊆ C.target :=
  fun x hx => ⟨⟨(e hx).1, C.inward x hx⟩, fun hj => (e hx).2 (C.sub hj)⟩

def ClearOver (W : Set O) : Prop :=
  Disjoint (hit C.side P.unitBox (P.units O) C.J) (restricted P.mapPoint P.solid O ⁻¹' W)

theorem opposite (e : O ⊆ U \ L) (hL : IsClosed L) {W : Set O} (hw : C.ClearOver W) :
    Opposite (P.continuous_restriction O) (ContinuousMap.inclusion (C.subset e))
      (ContinuousMap.inclusion e) W := by
  let _ : ContractibleSpace P.R.base := P.R.contractible
  have hx (x : P.Domain O) : P.unitBox (P.units O x) ∉ L := by
    rw [P.units_spec]
    exact (e x.property.2).2
  have hi (x : P.Domain O) : C.side.inward C.a (C.z (P.unitBox (P.units O x))) := by
    rw [P.units_spec]
    exact C.inward _ x.property.2
  obtain ⟨closed, op, incl, h, k⟩ := opposite_slides C.side hL C.closed C.sub
    P.box_one P.box_maps hx P.box_caps (P.box_monotone C.z C.order) hi C.cap
  refine ⟨_, _, closed.isOpen_compl, op, ?_, ?_, P.after_inclusion _ h, P.after_inclusion _ k⟩
  · intro x
    exact or_iff_not_imp_left.mpr fun t => incl (not_not.mp t)
  · exact fun _ hx hy => disjoint_left.mp hw hy hx

end Cut

/-- One neighborhood works for all tails disjoint from a fixed
relatively open central subarc. -/
theorem common_open {A B : Set E} (hA : IsClosed (L \ A)) (ha : (0 : E) ∈ L ∩ A)
    (op : IsOpen B) (hb : (0 : E) ∈ B) (O : Set E) :
    ∃ W : Set E, IsOpen W ∧ (0 : E) ∈ W ∧ W ⊆ B \ (L \ A) ∧
      ∀ C : P.Cut O, C.J ⊆ L \ A → C.ClearOver (Subtype.val ⁻¹' W) := by
  let _ : CompactSpace P.R.base := isCompact_iff_compactSpace.mp P.R.compact
  obtain ⟨W, ho, h0, hsub, hv⟩ := common_neighborhood (P.units O) P.box_one hA ha op hb
  refine ⟨W, ho, h0, hsub, fun C hc => disjoint_left.mpr ?_⟩
  intro x hhit h
  apply disjoint_left.mp (hv C.side C.J hc) hhit
  change P.unitBox (P.units O x) ∈ W
  rw [P.units_spec]
  exact h

end Family.Patch
end
end Quadrisecants
