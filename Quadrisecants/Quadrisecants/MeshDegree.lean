import Quadrisecants.MeshComplex

/-! Gluing degree classes along open covers. Injectivity of the
three-dimensional boundary makes the intersection map injective. -/

namespace Quadrisecants.Mesh.Complex
open Set
noncomputable section

variable {E P M N L : Type*} [TopologicalSpace E] [T2Space E]
  [AddCommGroup P] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  (C : Complex E P M N L)

omit [T2Space E] in
theorem separated (h : Function.Injective C.d₃) : C.two.groups.Separated := by
  intro A B _ _ _ x ha hb
  obtain ⟨z,rfl⟩ := C.two.mk_surjective _ x
  unfold Quadrisecants.Complement.Groups.res at ha hb
  rw [C.two.map_mk,C.two.mk_zero_iff,C.bound₂] at ha hb
  obtain ⟨a,ha,ea⟩ := ha
  obtain ⟨b,hb,eb⟩ := hb
  have e : a = b := h (ea.trans eb.symm)
  subst b
  rw [C.two.mk_zero_iff,C.bound₂]
  exact ⟨a,by rw [compl_union]; exact C.cubes.inter ha hb,ea⟩

theorem glue {A B : Set E} (ha : IsCompact A) (hb : IsCompact B)
    (x : C.two.groups.H Aᶜ) (y : C.two.groups.H Bᶜ)
    (e : C.two.groups.res (inter_subset_left (t := B)) x =
      C.two.groups.res (inter_subset_right (s := A)) y) :
    ∃ w : C.two.groups.H (A ∪ B)ᶜ, C.two.groups.res subset_union_left w = x ∧
      C.two.groups.res subset_union_right w = y := by
  obtain ⟨a,rfl⟩ := C.two.mk_surjective _ x
  obtain ⟨b,rfl⟩ := C.two.mk_surjective _ y
  unfold Quadrisecants.Complement.Groups.res at e
  rw [C.two.map_mk,C.two.map_mk,C.two.mk_eq_iff,C.bound₂] at e
  obtain ⟨c,hc,h⟩ := e
  change C.d₃ c = a.val - b.val at h
  rw [compl_inter] at hc
  obtain ⟨s,hs,t,ht,rfl⟩ := C.cubes.split ha.isClosed.isOpen_compl hb.isClosed.isOpen_compl _ hc
  rw [map_add] at h
  have eq : a.val - C.d₃ s = b.val + C.d₃ t := by
    calc
      _ = b.val + ((a.val - b.val) - C.d₃ s) := by abel
      _ = _ := by rw [← h]; abel
  have sup : a.val - C.d₃ s ∈ C.faces.part (A ∪ B)ᶜ := by
    rw [compl_union]
    apply C.faces.inter
    · exact (C.faces.part _).sub_mem (C.supported₂ a) (C.cube hs)
    rw [eq]
    exact (C.faces.part _).add_mem (C.supported₂ b) (C.cube ht)
  let z : C.two.Z (A ∪ B)ᶜ := ⟨_,C.cycle₂.mpr ⟨sup,by rw [map_sub,C.closed₂,C.zero₂,sub_self]⟩⟩
  refine ⟨C.two.mk _ z,?_,?_⟩
  · unfold Quadrisecants.Complement.Groups.res
    rw [C.two.map_mk,C.two.mk_eq_iff,C.bound₂]
    refine ⟨-s,(C.cubes.part Aᶜ).neg_mem hs,?_⟩
    change C.d₃ (-s) = a.val - C.d₃ s - a.val
    rw [map_neg]
    abel
  · unfold Quadrisecants.Complement.Groups.res
    rw [C.two.map_mk,C.two.mk_eq_iff,C.bound₂]
    refine ⟨t,ht,?_⟩
    change C.d₃ t = a.val - C.d₃ s - b.val
    rw [eq,add_sub_cancel_left]

end
end Quadrisecants.Mesh.Complex
