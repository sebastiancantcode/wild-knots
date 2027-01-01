import Quadrisecants.MeshConnecting

/-! Exactness at the first two homology groups and naturality for
inclusions of open covers. -/

namespace Quadrisecants.Mesh.Complex
open Set
noncomputable section

variable {E P M N L : Type*} [TopologicalSpace E]
  [AddCommGroup P] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  (C : Complex E P M N L) {S U V T A B : Set E}
  (cov : S = U ∪ V) (ou : IsOpen U) (ov : IsOpen V)

theorem natural (cov' : T = A ∪ B) (oa : IsOpen A) (ob : IsOpen B)
    (s : U ⊆ A) (t : V ⊆ B) (r : S ⊆ T) (x : C.two.groups.H S) :
    C.delta cov' oa ob (C.two.groups.map r x) =
      C.one.groups.map (inter_subset_inter s t) (C.delta cov ou ov x) := by
  apply Connect.unique cov' oa ob (C.delta_spec _ _ _ _)
  generalize hy : C.delta cov ou ov x = y
  have d := C.delta_spec cov ou ov x
  rw [hy] at d
  obtain ⟨z,w,a,b,ha,hb,e,h,rfl,rfl⟩ := d
  exact ⟨⟨z.val,C.two.monoZ r z.property⟩,
    ⟨w.val,C.one.monoZ (inter_subset_inter s t) w.property⟩,a,b,
    C.faces.mono s ha,C.faces.mono t hb,e,h,rfl,rfl⟩

theorem exact₁ (y : C.one.groups.H (U ∩ V))
    (hu : C.one.groups.map inter_subset_left y = 0)
    (hv : C.one.groups.map inter_subset_right y = 0) :
    ∃ x, C.delta cov ou ov x = y := by
  obtain ⟨w,rfl⟩ := C.one.mk_surjective _ y
  rw [C.one.map_mk, C.one.mk_zero_iff, C.bound₁] at hu hv
  obtain ⟨a,ha,h⟩ := hu
  obtain ⟨b,hb,k⟩ := hv
  change C.d₂ a = w.val at h
  change C.d₂ b = w.val at k
  have hz : a - b ∈ C.two.Z S := by
    apply C.cycle₂.mpr
    refine ⟨?_,by rw [map_sub,h,k,sub_self]⟩
    exact (C.faces.part S).sub_mem
      (C.faces.mono (subset_union_left.trans cov.symm.subset) ha)
      (C.faces.mono (subset_union_right.trans cov.symm.subset) hb)
  refine ⟨C.two.mk _ ⟨_,hz⟩,Connect.unique cov ou ov (C.delta_spec _ _ _ _) ?_⟩
  exact ⟨⟨_,hz⟩,w,a,-b,ha,(C.faces.part V).neg_mem hb,(sub_eq_add_neg a b).symm,h,rfl,rfl⟩

theorem exact₂ (x : C.two.groups.H S) : C.delta cov ou ov x = 0 ↔
    ∃ a b, C.two.groups.map (subset_union_left.trans cov.symm.subset) a +
      C.two.groups.map (subset_union_right.trans cov.symm.subset) b = x := by
  have l : U ⊆ S := subset_union_left.trans cov.symm.subset
  have r : V ⊆ S := subset_union_right.trans cov.symm.subset
  constructor
  · intro h
    have d := C.delta_spec cov ou ov x
    rw [h] at d
    obtain ⟨z,w,a,b,ha,hb,e,f,rfl,hw⟩ := d
    obtain ⟨c,hc,dc⟩ := C.bound₁.mp ((C.one.mk_zero_iff w).mp hw)
    have pair : C.d₂ a + C.d₂ b = 0 := by rw [← map_add,e,C.closed₂]
    let a' : C.two.Z U := ⟨a-c,C.cycle₂.mpr
      ⟨(C.faces.part U).sub_mem ha (C.faces.mono inter_subset_left hc),
        by rw [map_sub,f,dc,sub_self]⟩⟩
    let b' : C.two.Z V := ⟨b+c,C.cycle₂.mpr
      ⟨(C.faces.part V).add_mem hb (C.faces.mono inter_subset_right hc),
        by rw [map_add,dc,← f,add_comm,pair]⟩⟩
    refine ⟨C.two.mk U a',C.two.mk V b',?_⟩
    rw [C.two.map_mk,C.two.map_mk,← map_add]
    congr 1
    apply Subtype.ext
    change a-c+(b+c) = z.val
    rw [← e]
    abel
  · rintro ⟨a,b,rfl⟩
    obtain ⟨u,rfl⟩ := C.two.mk_surjective _ a
    obtain ⟨v,rfl⟩ := C.two.mk_surjective _ b
    apply Connect.unique cov ou ov (C.delta_spec _ _ _ _)
    let u' : C.two.Z S := ⟨u.val,C.two.monoZ l u.property⟩
    let v' : C.two.Z S := ⟨v.val,C.two.monoZ r v.property⟩
    exact ⟨u'+v',0,u.val,v.val,C.supported₂ u,C.supported₂ v,rfl,
      C.closed₂ u,map_add (C.two.mk S) u' v',map_zero _⟩

end
end Quadrisecants.Mesh.Complex
