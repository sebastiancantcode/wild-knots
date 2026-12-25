module

public import WildKnot.SingularRanks
public import WildKnot.CutComparisonInteriorEquiv
public import WildKnot.FiniteCompatible

@[expose] public section

/-!
# Changing the angular axis in the completed complement complex

The exterior and overlap use fixed finite covers. Their bounds therefore
apply simultaneously at every positive exponent. Both decompositions
have the same inner region, where a bounded lift compares the phases.
-/

namespace WildKnot.Energy
open Set Topology Module Chains
noncomputable section

def inclusionEquiv₀ {Y : Type} [TopologicalSpace Y] {S T : Set Y}
    (r : ℕ) (q : C(↥T,Target)) (h : S ⊆ T) :
    (cells (q.comp (ContinuousMap.inclusion h)) r).all.complex.H₀ ≃ₗ[Coeff]
      (part q r (Subtype.val ⁻¹' S)).complex.H₀ := by
  have he : range (ContinuousMap.inclusion h) = Subtype.val ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · exact fun hx => ⟨⟨x.val,hx⟩,rfl⟩
  rw [← he]
  exact embeddingEquiv₀ q r _ (IsEmbedding.inclusion h)

namespace ExteriorCut
variable {K : Curves} {s : BallFamily} (A : ExteriorCut K s)
  (q : AngularAxis) (hq : s.outer ⊆ q.domain) (r : ℕ)

def exterior := part (phases K q) r (Subtype.val ⁻¹' (q.domain \ A.Z))

def overlap := part (phases K q) r (Subtype.val ⁻¹' (s.inner \ A.Z))

theorem seam :
    (A.exterior q r).inter (innerPart K q s r) = A.overlap q r := by
  unfold exterior innerPart overlap
  rw [Energy.inter]
  congr 1
  ext x
  exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨x.property.1,h.2⟩,h.1,x.property.2⟩⟩

def wholeEquiv :
    ((A.exterior q r).union (innerPart K q s r)).H₁ ≃ₗ[Coeff] (system K q r).H₁ := by
  have hu := (q.isOpen.sdiff A.closed).preimage (continuous_subtypeVal (p := (· ∈ domain K q)))
  have hv := (s.isOpen.sdiff (isCompact_range K.continuous).isClosed).preimage
    (continuous_subtypeVal (p := (· ∈ domain K q)))
  have cover : (Subtype.val ⁻¹' (q.domain \ A.Z)) ∪
      (Subtype.val ⁻¹' (s.inner \ range K)) = (univ : Set ↥(domain K q)) := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x.val ∈ A.Z
    · exact Or.inr ⟨A.sub h,x.property.2⟩
    · exact Or.inl ⟨x.property.1,h⟩
  have e := excision (phases K q) r hu hv
  rw [cover, Energy.all] at e
  exact e

def cost := max (A.outerCover q).cost (A.overlapCover q hq).cost

def axisPiece {n : ℕ} (hn : A.cost q hq ≤ n) : FiniteAxisPiece (system K q r) n := by
  obtain ⟨ho,hs⟩ := max_le_iff.mp hn
  let u := inclusionEquiv r (phases K q) (A.outerIncl q)
  let v := inclusionEquiv r (phases K q) (A.overlapIncl q hq)
  let w := inclusionEquiv₀ r (phases K q) (A.overlapIncl q hq)
  obtain ⟨fu,bu⟩ := (A.outerCover q).one_bound r
  obtain ⟨fv,bv⟩ := (A.overlapCover q hq).one_bound r
  obtain ⟨fw,bw⟩ := (A.overlapCover q hq).zero_bound r
  refine ⟨cells (phases K q) r,A.exterior q r,innerPart K q s r,?_,?_,?_,
    Module.Finite.equiv u,?_,?_,A.wholeEquiv q r⟩
  · rw [A.seam]
    exact Module.Finite.equiv w
  · rw [A.seam]
    exact w.finrank_eq.symm.trans_le (bw.trans hs)
  · rw [A.seam]
    exact Module.Finite.equiv v
  · rw [A.seam]
    exact v.finrank_eq.symm.trans_le (bv.trans hs)
  · exact u.finrank_eq.symm.trans_le (bu.trans ho)

end ExteriorCut

/-- The local chart hypothesis alone suffices for compatibility. -/
theorem compatibleOfCharts (charts : ∀ K : Curves, IsEmbedding K → ∀ q,
    AngularAxis.valid K q → ∀ r, 0 < r →
      Nonempty (BoundedPatch (fun L => system L q r) K r)) : FiniteCompatible system where
  charts := charts
  compare K _ q p _ _ s g B hk hd hg := by
    let A := ExteriorCut.choose hk
    have hq := hd.trans inter_subset_left
    have hp := hd.trans inter_subset_right
    refine ⟨max (A.cost q hq) (A.cost p hp),fun r _ =>
      ⟨A.axisPiece q hq r (le_max_left _ _),A.axisPiece p hp r (le_max_right _ _),?_⟩⟩
    exact ⟨innerPartEquiv K hq hp g B hg r⟩

end
end WildKnot.Energy
