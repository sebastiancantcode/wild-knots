import Quadrisecants.ArcAbelian
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Restriction on reduced locally constant functions detects every class
precisely when the source has at most one component or the smaller set
meets every component. This includes empty exterior parameter sets. -/

namespace Quadrisecants.Family
open Set
noncomputable section

namespace ExteriorClass
variable {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]

theorem on_component (u : LocallyConstant S ℤ) {x y : S}
    (e : ConnectedComponents.mk x = ConnectedComponents.mk y) : u x = u y :=
  congrArg u.continuous.connectedComponentsLift e

theorem separate [CompactSpace S] [T2Space S] {p : ConnectedComponents S}
    {F : Set (ConnectedComponents S)} (hF : IsClosed F) (hp : p ∉ F) :
    ∃ u : LocallyConstant S ℤ, (∀ x, ConnectedComponents.mk x = p → u x = 1) ∧
      (∀ x, ConnectedComponents.mk x ∈ F → u x = 0) := by
  obtain ⟨V,hV,hpV,sub⟩ := exists_isClopen_mem_of_isOpen hF.isOpen_compl hp
  have cl := hV.preimage ConnectedComponents.continuous_coe
  let u := LocallyConstant.const S (1 : ℤ)
  refine ⟨u.indicator cl,fun x e => ?_,fun x hx => ?_⟩
  · exact u.indicator_of_mem cl (show ConnectedComponents.mk x ∈ V from e.symm ▸ hpV)
  · exact u.indicator_of_notMem cl (fun h => sub h hx)

theorem pull_injective_iff [CompactSpace S] [T2Space S] [CompactSpace T] (f : C(T,S)) :
    Function.Injective (pull f) ↔ Subsingleton (ConnectedComponents S) ∨
      Function.Surjective (ConnectedComponents.mk ∘ f) := by
  constructor
  · intro inj
    by_cases h : Subsingleton (ConnectedComponents S)
    · exact .inl h
    have := not_subsingleton_iff_nontrivial.mp h
    right
    intro p
    by_contra hp
    obtain ⟨q,hq⟩ := exists_ne p
    let g := ConnectedComponents.mk ∘ f
    have cg : Continuous g := ConnectedComponents.continuous_coe.comp f.continuous
    have cl : IsClosed (range g ∪ {q}) := (isCompact_range cg).isClosed.union isClosed_singleton
    obtain ⟨u,hu,hu'⟩ := separate (p := p) cl (by
      rintro (e|e)
      · exact hp e
      · exact hq (Eq.symm e))

    have hu0 : mk u = 0 := by
      apply inj
      rw [map_zero,pull_mk,mk_zero]
      exact ⟨0,fun y => hu' (f y) (.inl (mem_range_self y))⟩
    obtain ⟨c,hc⟩ := (mk_zero _).mp hu0
    obtain ⟨x,hx⟩ := ConnectedComponents.surjective_coe p
    obtain ⟨y,hy⟩ := ConnectedComponents.surjective_coe q
    exact one_ne_zero (((hu x hx).symm.trans (hc x)).trans
      ((hc y).symm.trans (hu' y (.inr hy))))
  · intro h
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨u,rfl⟩ := mk_surjective z
    rw [pull_mk,mk_zero] at hz
    rw [mk_zero]
    rcases h with h|h
    · cases isEmpty_or_nonempty S with
      | inl _ => exact ⟨0,fun x => isEmptyElim x⟩
      | inr hx =>
        obtain ⟨x⟩ := hx
        exact ⟨u x,fun y => on_component u (h.elim _ _)⟩
    · obtain ⟨c,hc⟩ := hz
      refine ⟨c,fun x => ?_⟩
      obtain ⟨y,e⟩ := h (ConnectedComponents.mk x)
      exact (on_component u (show ConnectedComponents.mk (f y) = _ from e)).symm.trans (hc y)

end ExteriorClass

namespace ArcRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Set E} {A : ParamArc L}

theorem abelianMap_injective_iff (X Y : ArcRegion A) (hd : Module.finrank ℝ E = 3)
    (x : ↥(X.O \ X.J)) (arc : Y.I ⊆ X.I) (region : X.O ⊆ Y.O) :
    let f := ContinuousMap.inclusion (X.incl Y arc region)
    Function.Injective (Group.Abelianization.map (FundamentalGroup.map f x)) ↔
      Subsingleton (ConnectedComponents X.exterior) ∨
      Function.Surjective (ConnectedComponents.mk ∘ Set.inclusion (X.restrict Y arc region)) := by
  let := isCompact_iff_compactSpace.mp X.compact_exterior
  let := isCompact_iff_compactSpace.mp Y.compact_exterior
  let f := ContinuousMap.inclusion (X.incl Y arc region)
  let i := ContinuousMap.inclusion (X.restrict Y arc region)
  let a := Group.Abelianization.map (FundamentalGroup.map f x)
  let b := ExteriorClass.pull i
  let e := (X.abelianEquiv hd x).toEquiv.trans Multiplicative.toAdd
  let d := (Y.abelianEquiv hd (f x)).toEquiv.trans Multiplicative.toAdd
  have nat (g) : b (e g) = d (a g) := X.abelianEquiv_natural Y hd x arc region g
  change Function.Injective a ↔ Subsingleton _ ∨ Function.Surjective (ConnectedComponents.mk ∘ i)
  rw [← ExteriorClass.pull_injective_iff i]
  constructor
  · intro ha u v eq
    obtain ⟨g,rfl⟩ := e.surjective u
    obtain ⟨h,rfl⟩ := e.surjective v
    rw [nat,nat] at eq
    exact congrArg e (ha (d.injective eq))
  · intro hb g h eq
    apply e.injective
    apply hb
    rw [nat,nat,eq]

end ArcRegion
end
end Quadrisecants.Family

