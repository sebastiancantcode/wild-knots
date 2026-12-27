module

public import Product.Cutoff
public import Product.Charts

@[expose] public section
namespace WildKnot.Ambient
noncomputable section
open Topology Set Filter

variable {N X S : Type} [TopologicalSpace N] [TopologicalSpace X] [TopologicalSpace S]

abbrev Character (K : C(N,S)) := C(↥((range K)ᶜ),Angle)

def restrict {K : C(N,X)} (i : C(X,S)) (hi : IsOpenEmbedding i)
    (m : Character (i.comp K)) : Character K where
  toFun x := m ⟨i x.val,fun ⟨y,h⟩ => x.property ⟨y,hi.injective h⟩⟩
  continuous_toFun := m.continuous.comp ((i.continuous.comp continuous_subtypeVal).subtype_mk _)

theorem extend [CompactSpace N] [T2Space X] [T2Space S] (K : C(N,X)) (i : C(X,S))
    (hi : IsOpenEmbedding i) (m : Character K) {T : Set X} (hT : IsCompact T)
    (hm : ∀ x : ↥((range K)ᶜ), x.val ∉ T → m x = 0) :
    ∃ M : Character (i.comp K), restrict i hi M = m := by
  let j : ↥((range K)ᶜ) → S := i ∘ Subtype.val
  have hj : IsOpenEmbedding j := hi.comp
    (isCompact_range K.continuous).isClosed.isOpen_compl.isOpenEmbedding_subtypeVal
  let g := Function.extend j m (fun _ => (0:Angle))
  have hg (x) : g (j x) = m x := hj.injective.extend_apply _ _ _
  have van (y : S) (hy : y ∉ i '' T) : g y = 0 := by
    by_cases h : y ∈ range j
    · obtain ⟨x,rfl⟩ := h
      exact (hg x).trans (hm x (fun h => hy ⟨_,h,rfl⟩))
    · exact Function.extend_apply' _ _ _ h
  have c (y : S) (hy : y ∉ range (i.comp K)) : ContinuousAt g y := by
    by_cases h : y ∈ range i
    · obtain ⟨x,rfl⟩ := h
      have hx : x ∉ range K := fun ⟨z,e⟩ => hy ⟨z,congrArg i e⟩
      apply (hj.continuousAt_iff (g := g) (x := ⟨x,hx⟩)).mp
      rw [show g ∘ j = m from funext hg]
      exact m.continuous.continuousAt
    · have h' : y ∉ i '' T := fun ⟨z,_,e⟩ => h ⟨z,e⟩
      exact (continuousAt_const (y := (0 : Angle))).congr_of_eventuallyEq
        (((hT.image i.continuous).isClosed.isOpen_compl.eventually_mem h').mono van)
  let M : Character (i.comp K) :=
    ⟨fun y => g y.val,continuous_iff_continuousAt.mpr fun y =>
      (c y.val y.property).comp continuousAt_subtypeVal⟩
  exact ⟨M,ContinuousMap.ext hg⟩

end
end WildKnot.Ambient
