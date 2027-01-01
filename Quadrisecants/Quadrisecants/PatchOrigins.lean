import Quadrisecants.FiberSection
import Quadrisecants.CornerPatch
import Quadrisecants.ProperBox

/-! Local sections on the full preimage of a target neighborhood. -/
namespace Quadrisecants

open Set
namespace Fiber
variable {X Y T : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  {f : X → Y} {π : T → X}

theorem full_neighborhood (hf : IsClosedMap f) {a : Y} {S : Set X}
    (ho : IsOpen S) (hs : f ⁻¹' {a} ⊆ S) :
    ∃ V, IsOpen V ∧ a ∈ V ∧ f ⁻¹' V ⊆ S := by
  refine ⟨(f '' Sᶜ)ᶜ,(hf _ ho.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,e⟩
    exact hx (hs e)
  · intro x hx
    by_contra h
    exact hx ⟨x,h,rfl⟩

variable [T2Space X]

theorem origins (hf : IsProperMap f) {a : Y} {x y : X → ℝ}
    (h : NoCorner (f ⁻¹' {a}) x y) (cx : Continuous x) (cy : Continuous y)
    (p : IsLocalHomeomorph π) (sur : Function.Surjective π) (r : Homogeneous π) :
    ∃ V, IsOpen V ∧ a ∈ V ∧ HasSection π (f ⁻¹' V) := by
  obtain ⟨S,ho,hs,s,c,eq⟩ := h.section_near (hf.isCompact_preimage isCompact_singleton)
    cx cy p sur r
  obtain ⟨V,o,v,sub⟩ := full_neighborhood hf.isClosedMap ho hs
  exact ⟨V,o,v,s,c.mono sub,fun z hz => eq z (sub hz)⟩

omit [T2Space X] [TopologicalSpace X] [TopologicalSpace Y] in
theorem NoCorner.pull {D : Set Y} {x y : Y → ℝ} {S : Set X}
    (h : NoCorner D x y) (sub : MapsTo f S D) (inj : InjOn f S) :
    NoCorner S (x ∘ f) (y ∘ f) :=
  fun _ hi => (h _ (sub hi)).imp
    (fun H _ hj e => inj hj hi (H _ (sub hj) e))
    (fun H _ hj e => inj hj hi (H _ (sub hj) e))

end Fiber
namespace Family.Patch
open Fiber

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U : Set E} {w : Window K}

/-- Even a disconnected fiber admits one choice of local origins on the
full preimage of some target neighborhood. The target O can already be
a small trivializing open set for the coefficient system. -/
theorem origins (P : Patch w L U) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} (a : O) {T : Type*} [TopologicalSpace T]
    {π : T → ↥(P.solid ∩ P.mapPoint ⁻¹' O)} (p : IsLocalHomeomorph π)
    (sur : Function.Surjective π) (r : Homogeneous π) :
    ∃ V, IsOpen V ∧ a ∈ V ∧ HasSection π (restricted P.mapPoint P.solid O ⁻¹' V) := by
  have sub : MapsTo Subtype.val (restricted P.mapPoint P.solid O ⁻¹' {a})
      (P.solid ∩ P.mapPoint ⁻¹' {a.val}) :=
    fun i hi => ⟨i.property.1,congrArg Subtype.val
      (show restricted P.mapPoint P.solid O i = a from hi)⟩
  exact Fiber.origins (proper_on_preimage P.compact P.cont)
    ((P.noCorner h c a).pull sub Subtype.val_injective.injOn)
    ((c.cx.comp continuous_fst).comp continuous_subtype_val)
    ((c.cy.comp continuous_fst).comp continuous_subtype_val) p sur r

end Family.Patch
end Quadrisecants
