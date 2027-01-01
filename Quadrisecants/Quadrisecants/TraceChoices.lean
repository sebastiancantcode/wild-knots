import Quadrisecants.TraceAtlas

namespace Quadrisecants.Trace
open Set Fiber
noncomputable section

attribute [local instance] Atlas.top

variable {X Y ι M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}

namespace Atlas.Choices
variable {A : Atlas f U g q d} (C : A.Choices)

def disp (a b : Y) (x : X) := A.diff (C.i a) (C.i b) (C.s a x) (C.s b x)

theorem lifts : Lifts f C.V (fun a b => g (C.i a) (C.i b)) q
    (fun a b => d (C.i a) (C.i b)) C.disp := by
  constructor
  · intro a b
    let D := f ⁻¹' (C.V a ∩ C.V b)
    have eq (x : D) : A.π (C.i a) (C.s a x) = A.π (C.i b) (C.s b x) :=
      (C.section_eq a x x.property.1).trans (C.section_eq b x x.property.2).symm
    let t : D → ↥(matched (A.π (C.i a)) (A.π (C.i b))) :=
      fun x => ⟨(C.s a x,C.s b x),eq x⟩
    have ct : Continuous t :=
      (((C.cont a).comp_continuous continuous_subtype_val (fun x : D => x.property.1)).prodMk
        ((C.cont b).comp_continuous continuous_subtype_val (fun x : D => x.property.2))).subtype_mk _
    unfold Parallel
    have p : Parallel (matched (A.π (C.i a)) (A.π (C.i b)))
        (Function.uncurry (A.diff (C.i a) (C.i b))) := A.constant _ _
    unfold Parallel at p
    exact p.comp_continuous ct
  · intro a b x ha hb
    have e := C.section_eq a x ha
    have h := A.projects _ _ _ _ (e.trans (C.section_eq b x hb).symm)
    rw [e] at h
    exact h
  · intro a b c x ha hb hc
    have e := C.section_eq a x ha
    have e' := C.section_eq b x hb
    have h := A.chain _ _ _ _ _ _ (e.trans e'.symm) (e'.trans (C.section_eq c x hc).symm)
    rw [e] at h
    exact h

theorem origin {W : Set Y} (t : A.Trivial W) :
    Origin f C.V (fun a b => g (C.i a) (C.i b)) C.disp W
      (fun a x => t.val (C.i a) (C.s a x)) := by
  constructor
  · intro a
    let D := f ⁻¹' (C.V a ∩ W)
    have mem (x : D) : C.s a x ∈ (f ∘ A.π (C.i a)) ⁻¹' W := by
      change f (A.π (C.i a) (C.s a x)) ∈ W
      rw [C.section_eq a x x.property.1]
      exact x.property.2
    have ct : Continuous (fun x : D => (⟨C.s a x,mem x⟩ : ↥((f ∘ A.π (C.i a)) ⁻¹' W))) :=
      ((C.cont a).comp_continuous continuous_subtype_val (fun x : D => x.property.1)).subtype_mk _
    have p := t.parallel (C.i a)
    unfold Parallel at p
    exact p.comp_continuous ct
  · intro a b x ha hb hw
    have e := C.section_eq a x ha
    have h := t.shift _ _ _ _ (e.trans (C.section_eq b x hb).symm) (by rwa [e])
    rw [e] at h
    exact h

end Atlas.Choices
end
end Quadrisecants.Trace
