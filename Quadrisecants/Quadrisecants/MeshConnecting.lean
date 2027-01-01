import Quadrisecants.MeshComplex

/-!
# The connecting homomorphism, independent of the choice of splitting

A witness consists of a cycle z, a decomposition z = a + b on the
cover, and the overlap cycle w = ∂a. Differences of witnesses are
handled by splitting one three-chain and taking its boundary.
-/

namespace Quadrisecants.Mesh.Complex
open Set
noncomputable section

variable {E P M N L : Type*} [TopologicalSpace E]
  [AddCommGroup P] [AddCommGroup M] [AddCommGroup N] [AddCommGroup L]
  (C : Complex E P M N L) {S U V : Set E}

def Connect (S U V : Set E) (x : C.two.groups.H S) (y : C.one.groups.H (U ∩ V)) : Prop :=
  ∃ (z : C.two.Z S) (w : C.one.Z (U ∩ V)) (a b : M), a ∈ C.faces.part U ∧
    b ∈ C.faces.part V ∧ a + b = z.val ∧ C.d₂ a = w.val ∧ C.two.mk S z = x ∧
    C.one.mk (U ∩ V) w = y

theorem connect_exists (cov : S = U ∪ V) (ou : IsOpen U) (ov : IsOpen V)
    (x : C.two.groups.H S) : ∃ y, C.Connect S U V x y := by
  subst S
  obtain ⟨z,rfl⟩ := C.two.mk_surjective _ x
  obtain ⟨a,ha,b,hb,e⟩ := C.faces.split ou ov _ (C.supported₂ z)
  have h : C.d₂ a + C.d₂ b = 0 := by rw [← map_add, e, C.closed₂]
  have hv : C.d₂ a ∈ C.edges.part V := by
    rw [eq_neg_of_add_eq_zero_left h]
    exact (C.edges.part V).neg_mem (C.face hb)
  let w : C.one.Z (U ∩ V) := ⟨C.d₂ a, C.cycle₁.mpr
    ⟨C.edges.inter (C.face ha) hv,C.zero₁ a⟩⟩
  exact ⟨_,z,w,a,b,ha,hb,e,rfl,rfl,rfl⟩

variable {C}

theorem Connect.unique (cov : S = U ∪ V) (ou : IsOpen U) (ov : IsOpen V)
    {x : C.two.groups.H S} {y y' : C.one.groups.H (U ∩ V)}
    (p : C.Connect S U V x y) (q : C.Connect S U V x y') : y = y' := by
  subst S
  obtain ⟨z,w,a,b,ha,hb,e,d,rfl,rfl⟩ := p
  obtain ⟨z',w',a',b',ha',hb',e',d',m,rfl⟩ := q
  obtain ⟨c,hc,h⟩ := C.bound₂.mp ((C.two.mk_eq_iff z z').mp m.symm)
  obtain ⟨u,hu,v,hv,rfl⟩ := C.cubes.split ou ov c hc
  have eq : a - a' - C.d₃ u = C.d₃ v - (b - b') := by
    rw [map_add,← e,← e'] at h
    calc
      _ = (a + b) - (a' + b') - C.d₃ u - (b - b') := by abel
      _ = _ := by rw [← h]; abel
  have small : a - a' - C.d₃ u ∈ C.faces.part (U ∩ V) := by
    apply C.faces.inter
    · exact (C.faces.part U).sub_mem ((C.faces.part U).sub_mem ha ha') (C.cube hu)
    · rw [eq]
      exact (C.faces.part V).sub_mem (C.cube hv) ((C.faces.part V).sub_mem hb hb')
  apply (C.one.mk_eq_iff _ _).mpr
  refine C.bound₁.mpr ⟨_,small,?_⟩
  rw [map_sub, C.zero₂, sub_zero, map_sub, d,d']

theorem Connect.add {x x' : C.two.groups.H S} {y y' : C.one.groups.H (U ∩ V)}
    (p : C.Connect S U V x y) (q : C.Connect S U V x' y') :
    C.Connect S U V (x+x') (y+y') := by
  obtain ⟨z,w,a,b,ha,hb,e,d,rfl,rfl⟩ := p
  obtain ⟨z',w',a',b',ha',hb',e',d',rfl,rfl⟩ := q
  refine ⟨z+z',w+w',a+a',b+b',(C.faces.part U).add_mem ha ha',
    (C.faces.part V).add_mem hb hb',?_,?_,map_add _ _ _,map_add _ _ _⟩
  · rw [add_add_add_comm, e, e']
    rfl
  · rw [map_add, d, d']
    rfl

variable (C)

def delta (cov : S = U ∪ V) (ou : IsOpen U) (ov : IsOpen V) :
    C.two.groups.H S →+ C.one.groups.H (U ∩ V) where
  toFun x := (C.connect_exists cov ou ov x).choose
  map_zero' := Connect.unique cov ou ov (C.connect_exists cov ou ov 0).choose_spec
    ⟨0,0,0,0,(C.faces.part U).zero_mem,(C.faces.part V).zero_mem,zero_add _,map_zero _,
      map_zero _,map_zero _⟩
  map_add' x y := Connect.unique cov ou ov (C.connect_exists cov ou ov (x+y)).choose_spec
    ((C.connect_exists cov ou ov x).choose_spec.add (C.connect_exists cov ou ov y).choose_spec)

theorem delta_spec (cov : S = U ∪ V) (ou : IsOpen U) (ov : IsOpen V) (x : C.two.groups.H S) :
    C.Connect S U V x (C.delta cov ou ov x) := (C.connect_exists cov ou ov x).choose_spec

end
end Quadrisecants.Mesh.Complex
