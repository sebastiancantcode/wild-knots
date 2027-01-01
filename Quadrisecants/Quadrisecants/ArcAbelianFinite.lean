import Quadrisecants.ArcAbelianComponents
import Mathlib.RingTheory.Finiteness.Basic

/-! Finiteness of the component set is equivalent to finite generation of
the integral abelianization. Generators lift to finitely many locally
constant functions whose joint values must distinguish all components. -/

namespace Quadrisecants.Family
open Set
noncomputable section

namespace ExteriorClass
variable {S : Type*} [TopologicalSpace S]

def difference (x y : S) : ExteriorClass S →+ ℤ :=
  QuotientAddGroup.lift _ (AddMonoidHom.mk' (fun u : LocallyConstant S ℤ => u x - u y)
    (fun u v => by
      change (u x + v x) - (u y + v y) = _
      abel))
    (by
      rintro u ⟨c,hc⟩
      change u x - u y = 0
      rw [hc x,hc y,sub_self])

theorem difference_mk (x y : S) (u : LocallyConstant S ℤ) :
    difference x y (mk u) = u x - u y := rfl

theorem finite_of_fg [CompactSpace S] [T2Space S] (fg : AddGroup.FG (ExteriorClass S)) :
    Finite (ConnectedComponents S) := by
  obtain ⟨s,hs,hf⟩ := AddGroup.fg_iff.mp fg
  let : Finite s := hf
  choose u hu using fun i : s => mk_surjective i.val
  choose r hr using (ConnectedComponents.surjective_coe (α := S))
  let : ∀ i : s, Finite ↥(range (u i)) := fun i => (u i).range_finite
  let v (p : ConnectedComponents S) : ∀ i : s, ↥(range (u i)) :=
    fun i => ⟨u i (r p),mem_range_self (r p)⟩
  refine Finite.of_injective v ?_
  intro p q e
  have le : AddSubgroup.closure s ≤ (difference (r p) (r q)).ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    let i : s := ⟨z,hz⟩
    change difference (r p) (r q) i.val = 0
    rw [← hu i,difference_mk]
    exact sub_eq_zero.mpr (congrArg Subtype.val (congrFun e i))

  rw [hs] at le
  by_contra h
  obtain ⟨w,wp,wq⟩ := separate (p := p) (F := {q}) isClosed_singleton h
  have d : difference (r p) (r q) (mk w) = 0 := le (AddSubgroup.mem_top _)
  rw [difference_mk,wp _ (hr p),wq _ (hr q),sub_zero] at d
  exact one_ne_zero d

def fromComponents [CompactSpace S] [T2Space S] [Finite (ConnectedComponents S)] :
    (ConnectedComponents S → ℤ) →+ LocallyConstant S ℤ :=
  AddMonoidHom.mk' (fun u => ⟨u ∘ ConnectedComponents.mk,by
    apply (IsLocallyConstant.iff_continuous _).mpr
    exact (continuous_of_discreteTopology).comp ConnectedComponents.continuous_coe⟩)
    (fun _ _ => rfl)

theorem fg_iff [CompactSpace S] [T2Space S] :
    AddGroup.FG (ExteriorClass S) ↔ Finite (ConnectedComponents S) := by
  refine ⟨finite_of_fg,fun hf => ?_⟩
  have : AddGroup.FG (ConnectedComponents S → ℤ) :=
    Module.Finite.iff_addGroup_fg.mp inferInstance
  apply AddGroup.fg_of_surjective (f := mk.comp fromComponents)
  intro z
  obtain ⟨u,rfl⟩ := mk_surjective z
  exact ⟨u.continuous.connectedComponentsLift,rfl⟩

end ExteriorClass

namespace ArcRegion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Set E} {A : ParamArc L}
    (X : ArcRegion A) (hd : Module.finrank ℝ E = 3) (x : ↥(X.O \ X.J))

include hd in
theorem abelian_fg_iff :
    Group.FG (Group.Abelianization (FundamentalGroup ↥(X.O \ X.J) x)) ↔
      Finite (ConnectedComponents X.exterior) := by
  let := isCompact_iff_compactSpace.mp X.compact_exterior
  let e := X.abelianEquiv hd x
  rw [← ExteriorClass.fg_iff,AddGroup.fg_iff_mul_fg]
  exact ⟨fun h => Group.fg_of_surjective (hG := h) (f := e.toMonoidHom) e.surjective,
    fun h => Group.fg_of_surjective (hG := h) (f := e.symm.toMonoidHom) e.symm.surjective⟩

include hd in
theorem not_fg_of_infinite_exterior_components
    (h : Infinite (ConnectedComponents X.exterior)) :
    ¬ Group.FG (FundamentalGroup ↥(X.O \ X.J) x) := by
  intro fg
  have fin := (X.abelian_fg_iff hd x).mp
    (Group.fg_of_surjective (hG := fg) (Group.Abelianization.surjective_of _))
  exact h.not_finite fin

end ArcRegion
end
end Quadrisecants.Family

