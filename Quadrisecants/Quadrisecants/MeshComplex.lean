import Quadrisecants.MeshHomology

/-! Chains with supports and the two middle homology groups. -/

namespace Quadrisecants.Mesh
open Set
noncomputable section

structure Supports (E M : Type*) [TopologicalSpace E] [AddCommGroup M] where
  part : Set E → AddSubgroup M
  mono : Monotone part
  inter : ∀ {U V x}, x ∈ part U → x ∈ part V → x ∈ part (U ∩ V)
  split : ∀ {U V : Set E}, IsOpen U → IsOpen V → ∀ x ∈ part (U ∪ V),
    ∃ a ∈ part U, ∃ b ∈ part V, a+b = x
  compact : ∀ {U : Set E}, IsOpen U → ∀ x ∈ part U, ∃ K ⊆ U, IsCompact K ∧ x ∈ part K

variable {E P M N L : Type*} [TopologicalSpace E]
  [AddCommGroup P] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]

structure Complex (E P M N L : Type*) [TopologicalSpace E]
    [AddCommGroup P] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L] where
  cubes : Supports E P
  faces : Supports E M
  edges : Supports E N
  d₃ : P →+ M
  d₂ : M →+ N
  d₁ : N →+ L
  cube : ∀ {U x}, x ∈ cubes.part U → d₃ x ∈ faces.part U
  face : ∀ {U x}, x ∈ faces.part U → d₂ x ∈ edges.part U
  zero₂ : ∀ x, d₂ (d₃ x) = 0
  zero₁ : ∀ x, d₁ (d₂ x) = 0

def model (A : Supports E P) (B : Supports E M) (d : P →+ M) (e : M →+ N) : Model E M where
  Z U := B.part U ⊓ e.ker
  B U := (A.part U).map d
  monoZ _ _ h := inf_le_inf (B.mono h) le_rfl
  monoB _ _ h := AddSubgroup.map_mono (A.mono h)

namespace Complex
variable (C : Complex E P M N L) {U V : Set E}

def two := model C.cubes C.faces C.d₃ C.d₂
def one := model C.faces C.edges C.d₂ C.d₁

theorem cycle₂ {x : M} : x ∈ C.two.Z U ↔ x ∈ C.faces.part U ∧ C.d₂ x = 0 := Iff.rfl
theorem cycle₁ {x : N} : x ∈ C.one.Z U ↔ x ∈ C.edges.part U ∧ C.d₁ x = 0 := Iff.rfl

theorem bound₂ {x : M} : x ∈ C.two.B U ↔ ∃ t ∈ C.cubes.part U, C.d₃ t = x := Iff.rfl
theorem bound₁ {x : N} : x ∈ C.one.B U ↔ ∃ t ∈ C.faces.part U, C.d₂ t = x := Iff.rfl

theorem supported₂ (x : C.two.Z U) : x.val ∈ C.faces.part U := (C.cycle₂.mp x.property).1
theorem supported₁ (x : C.one.Z U) : x.val ∈ C.edges.part U := (C.cycle₁.mp x.property).1
theorem closed₂ (x : C.two.Z U) : C.d₂ x.val = 0 := (C.cycle₂.mp x.property).2
theorem closed₁ (x : C.one.Z U) : C.d₁ x.val = 0 := (C.cycle₁.mp x.property).2

end Complex

theorem model_localZero [T2Space E] (A : Supports E P) (B : Supports E M)
    (d : P →+ M) (e : M →+ N) :
    (model A B d e).groups.LocalZero := by
  let C := model A B d e
  intro K _ w x hx hw
  obtain ⟨z,rfl⟩ := C.mk_surjective _ w
  have hz : z.val ∈ (A.part {x}ᶜ).map d :=
    (C.mk_zero_iff ⟨z.val,C.monoZ (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))
      z.property⟩).mp hw
  obtain ⟨a,ha,eq⟩ := hz
  obtain ⟨S,sub,hs,h⟩ := A.compact isClosed_singleton.isOpen_compl a ha
  have sm : S ⊆ (K ∩ Sᶜ)ᶜ := fun _ ht h' => h'.2 ht
  refine ⟨Sᶜ,hs.isClosed.isOpen_compl,fun t => (sub t) rfl,?_⟩
  apply (C.mk_zero_iff ⟨z.val,C.monoZ (compl_subset_compl.mpr inter_subset_left) z.property⟩).mpr
  exact ⟨a,A.mono sm h,eq⟩

end
end Quadrisecants.Mesh
