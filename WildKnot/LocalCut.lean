module

public import WildKnot.Incidence
public import WildKnot.SubcomplexFilling
public import WildKnot.MayerAxes

@[expose] public section

/-!
# The local splitting from rational cuts and finite exterior coordinates

The algebraic inputs in this file are incidences in a rational cyclic cover,
the finite cut property in three degrees and the decomposition into two pieces.
From these inputs we obtain a projection and a way to compute it on any filling.
A fixed finite frame gives a common estimate for different triangulations.
-/

namespace WildKnot
open Chains Module
noncomputable section

/-- A fixed coordinate system on a finite exterior. -/
structure Frame (m : ℕ) where
  size : ℕ
  weight : Fin size → ℝ
  matrix : Vec size →ₗ[Coeff] Vec m

namespace Frame
variable {m : ℕ} (F : Frame m)

def loss : ℝ := (finite_bound F.weight F.matrix).choose

theorem bound (x : Vec F.size) (a : ℝ)
    (h : ∀ i, x i ≠ 0 → a ≤ F.weight i + ((x i).order : ℝ)) (j : Fin m) :
    F.matrix x j ≠ 0 → a - F.loss ≤ ((F.matrix x j).order : ℝ) :=
  (finite_bound F.weight F.matrix).choose_spec x a h j

end Frame

/-- A cover of the lifted-complement model by a finite exterior and the
complement in the handlebody. The indices on the skeleton are already relative
to the side of the auxiliary solid torus. -/
structure LocalCut (r m : ℕ) where
  D : Deck.Skeleton r
  cut : D.Cuts
  U : D.cells.Part
  V : D.cells.Part
  all₂ : ∀ i, i ∈ U.S₂ ∪ V.S₂
  U₃ : Set D.I₃
  V₃ : Set D.I₃
  faceU : ∀ i ∈ U₃, ∀ j, (D.d₃.down.twist D.k₃).entry i j ≠ 0 → j ∈ U.S₂
  faceV : ∀ i ∈ V₃, ∀ j, (D.d₃.down.twist D.k₃).entry i j ≠ 0 → j ∈ V.S₂
  all₃ : ∀ i, i ∈ U₃ ∪ V₃
  basis : (U.inter V).H₁ ≃ₗ[Coeff] Vec m

namespace LocalCut
variable {r m : ℕ} (L : LocalCut r m)

/-- Both completed contractions come from the cut hypothesis. -/
def cover : L.cut.filling.Cover where
  U := L.U
  V := L.V
  full₂ := L.all₂
  I₃ := L.D.I₃
  w₃ := L.D.w₃
  d₃ := L.D.d₃.down
  k₃ := L.D.k₃
  H₃ := L.cut.upper.H
  K₂ := L.cut.upper.K
  square₃ := L.cut.upper.sq
  contract₂ := L.cut.upper.contract
  U₃ := L.U₃
  V₃ := L.V₃
  faceU := L.faceU
  faceV := L.faceV
  full₃ := L.all₃

abbrev projection := L.cover.projection L.basis
abbrev interior : Vec m →ₗ[Coeff] L.V.H₁ := L.cover.interior L.basis

/-- The exterior frame and cycle representatives are chosen on the fixed
triangulation. The readout need agree with the class map only when the exterior
boundary is a cycle on the overlap. No agreement of arbitrary extensions
chosen in two different chain spaces is required. -/
structure Fixed (F : Frame m) where
  label : Fin F.size ≃ L.U.S₂
  weight : ∀ i, L.D.w₂ (label i).val = F.weight i
  rep : Vec m → L.cover.W.complex.C₁
  cycle : ∀ x, L.cover.W.complex.d₁ (rep x) = 0
  cls : ∀ x, L.cover.W.complex.cls (rep x) (cycle x) = L.basis.symm x
  read : ∀ (a : L.U.complex.C₂) (y : L.cover.W.complex.C₁)
      (hy : L.cover.W.complex.d₁ y = 0), (L.U.complex.d₂ a).val = y.val →
    F.matrix (fun i => a.val.val (label i).val) = L.basis (L.cover.W.complex.cls y hy)

variable {L} {F : Frame m} (h : L.Fixed F)

namespace Fixed

include h in
theorem finite : L.U.S₂.Finite := by
  let := Fintype.ofEquiv (Fin F.size) h.label
  exact Set.toFinite _

def z (x : Vec m) : Expanded L.D.w₁ := coordinates L.D.w₁ (h.rep x).val

theorem cycle_z (x : Vec m) : L.cut.filling.nextMap (h.z x) = 0 := by
  have hc : L.D.cells.d₁.linear (h.rep x).val = 0 := congrArg Subtype.val (h.cycle x)
  exact ((L.D.cells.d₁.coordinates_linear _).symm.trans (by rw [hc,map_zero]; rfl))

def sample : Expanded L.D.w₂ →+ Vec F.size where
  toFun p i := atIndex L.D.w₂ (h.label i).val p
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

def readout := F.matrix.toAddMonoidHom.comp h.sample

theorem recover_parts (x : Vec m) (a : L.U.complex.C₂) (b : L.V.complex.C₂)
    (he : L.D.cells.d₂.linear (a.val + b.val) = (h.rep x).val) :
    F.matrix (fun i => a.val.val (h.label i).val) = L.projection x := by
  let C := L.cover
  let t := h.rep x
  let y : C.U.complex.C₁ := C.U.complex.d₂ a
  have eq : y.val + (C.V.complex.d₂ b).val = t.val :=
    (map_add L.D.cells.d₂.linear a.val b.val).symm.trans he
  have hv : y.val ∈ supported L.D.w₁ C.V.S₁ := by
    have ht : t.val ∈ supported L.D.w₁ C.V.S₁ :=
      supported_mono _ Set.inter_subset_right t.property
    have hb : (C.V.complex.d₂ b).val ∈ supported L.D.w₁ C.V.S₁ :=
      (C.V.complex.d₂ b).property
    exact (eq_sub_of_add_eq eq).symm ▸ (supported L.D.w₁ C.V.S₁).sub_mem ht hb
  let c : C.W.complex.C₁ := ⟨y.val, fun i hi => by
    by_cases hu : i ∈ C.U.S₁
    · exact hv i (fun h' => hi ⟨hu,h'⟩)
    · exact y.property i hu⟩
  have hc : C.W.complex.d₁ c = 0 := Subtype.ext (L.D.cells.square a.val)
  rw [h.read a c hc rfl]
  apply L.basis.symm.injective
  apply C.split.injective
  erw [L.basis.symm_apply_apply, projection, C.split_projection L.basis x]
  have hcls : C.interior L.basis x = (C.split (C.W.complex.cls t (h.cycle x))).2 := by
    erw [show C.W.complex.cls t _ = L.basis.symm x from h.cls x]
    rfl
  erw [hcls, C.split_cls, C.split_cls]
  apply Prod.ext
  · exact (C.U.complex.cls_zero _).mpr ⟨a,rfl⟩
  · apply (C.V.complex.cls_eq _ _).mpr
    refine ⟨b,Subtype.ext ?_⟩
    change (C.V.complex.d₂ b).val = -y.val - -t.val
    rw [← eq]
    abel

theorem recover (x : Vec m) (p : Expanded L.D.w₂)
    (hp : L.cut.filling.boundary p = h.z x) :
    h.readout p = L.projection x := by
  let q := (coordinates L.D.w₂).symm p
  have hq : L.D.cells.d₂.linear q = (h.rep x).val := by
    apply (coordinates L.D.w₁).injective
    erw [Operator.coordinates_linear,show coordinates L.D.w₂ q = p from
      (coordinates L.D.w₂).apply_symm_apply p]
    exact hp
  let a := keep L.D.w₂ L.U.S₂ q
  let b := Submodule.inclusion (supported_mono L.D.w₂
    (show L.V.S₂ \ L.U.S₂ ⊆ L.V.S₂ from Set.sdiff_subset))
    (keep L.D.w₂ (L.V.S₂ \ L.U.S₂) q)
  let p' : (L.U.union L.V).complex.C₂ := ⟨q,fun i hi => (hi (L.all₂ i)).elim⟩
  have eq : a.val + b.val = q :=
    congrArg Subtype.val (glue_split L.D.w₂ L.U.S₂ L.V.S₂ p')
  have hs : h.sample p = fun i => a.val.val (h.label i).val := by
    funext i
    exact (Set.indicator_of_mem (h.label i).property q.val).symm
  change F.matrix (h.sample p) = _
  rw [hs]
  exact h.recover_parts x a b ((congrArg L.D.cells.d₂.linear eq).trans hq)

def test : TestComplex L.projection F.loss where
  D := L.cut.filling
  z := h.z
  cycle := h.cycle_z
  readout := h.readout
  recover := h.recover
  E := L.U.S₂
  finite := h.finite
  depends := by
    intro p c he
    exact congrArg F.matrix (show h.sample c = h.sample p from
      funext fun i => he (h.label i).property)
  read_bound := by
    intro p a hp
    apply F.bound (h.sample p)
    intro i
    rw [← h.weight]
    exact (weight_iff p a).mp hp (h.label i).val

end Fixed
end LocalCut

/-- Comparison with the other decomposition, in the original ambient space.
The maps on the surface and the two pieces must agree under the chosen
identifications. The Mayer–Vietoris statement and surjectivity are consequences. -/
structure Attachment {r m e : ℕ} (L : LocalCut r m) (A : MV.Chain)
    (j : Vec m →ₗ[Coeff] Vec e) where
  D : Cells
  exterior : D.Part
  interior : D.Part
  whole : (exterior.union interior).H₁ ≃ₗ[Coeff] A.H₁
  inner : interior.H₁ ≃ₗ[Coeff] L.V.H₁
  outer : exterior.H₁ ≃ₗ[Coeff] Vec e
  surface : (exterior.inter interior).H₁ ≃ₗ[Coeff] Vec m
  zero : Function.Surjective (exterior.inter interior).complex.d₁
  match_outer : ∀ x, outer ((exterior.boundaryMap interior x).1) = j (surface x)
  match_inner : ∀ x, inner ((exterior.boundaryMap interior x).2) = L.interior (surface x)

namespace Attachment
variable {r m e : ℕ} {L : LocalCut r m} {A : MV.Chain} {j : Vec m →ₗ[Coeff] Vec e}
    (B : Attachment L A j)

def gluing : (Vec e × L.V.H₁) →ₗ[Coeff] A.H₁ :=
  B.whole.toLinearMap.comp ((B.exterior.gluingMap B.interior).comp
    (B.outer.symm.prodCongr B.inner.symm).toLinearMap)

theorem onto : Function.Surjective B.gluing :=
  B.whole.surjective.comp ((B.exterior.surjective B.interior B.zero).comp
    (B.outer.symm.prodCongr B.inner.symm).surjective)

theorem exact : Function.Exact (j.prod L.interior) B.gluing := by
  intro y
  let f := B.outer.prodCongr B.inner
  have he (x) : f (B.exterior.boundaryMap B.interior x) = (j.prod L.interior) (B.surface x) :=
    Prod.ext (B.match_outer x) (B.match_inner x)
  change B.whole (B.exterior.gluingMap B.interior (f.symm y)) = 0 ↔ _
  rw [map_eq_zero_iff _ B.whole.injective, B.exterior.exactness B.interior]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨B.surface x,by rw [← he, hx, f.apply_symm_apply]⟩
  · rintro ⟨x,rfl⟩
    refine ⟨B.surface.symm x, f.injective ?_⟩
    rw [he,B.surface.apply_symm_apply,f.apply_symm_apply]

include B in
theorem finite : Module.Finite Coeff A.H₁ := by
  let : Module.Finite Coeff L.V.H₁ :=
    Module.Finite.of_surjective L.interior (L.cover.interior_surjective L.basis)
  exact Module.Finite.of_surjective B.gluing B.onto

include B in
theorem coordinates :
    ∃ (b : ℕ) (i : Vec m →ₗ[Coeff] Vec b)
      (q : Vec e × Vec b →ₗ[Coeff] Vec (finrank Coeff A.H₁)),
      Function.Surjective i ∧ Function.Exact (j.prod i) q ∧ Function.Surjective q ∧
        LinearMap.ker i = LinearMap.ker L.projection := by
  let : Module.Finite Coeff A.H₁ := B.finite
  let : Module.Finite Coeff L.V.H₁ :=
    Module.Finite.of_surjective L.interior (L.cover.interior_surjective L.basis)
  let b := L.V.complex.coords
  let c := A.coords
  let f := (LinearEquiv.refl Coeff (Vec e)).prodCongr b
  let i := b.toLinearMap.comp L.interior
  let q := c.toLinearMap.comp (B.gluing.comp f.symm.toLinearMap)
  have he (x) : f ((j.prod L.interior) x) = (j.prod i) x := rfl
  refine ⟨_,i,q,b.surjective.comp (L.cover.interior_surjective L.basis),?_,
    c.surjective.comp (B.onto.comp f.symm.surjective),?_⟩
  · intro y
    change c (B.gluing (f.symm y)) = 0 ↔ _
    rw [map_eq_zero_iff _ c.injective,B.exact]
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨x,by rw [← he,hx,f.apply_symm_apply]⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x, f.injective (by rw [he, f.apply_symm_apply])⟩
  · rw [← L.cover.ker_eq L.basis]
    ext x
    exact map_eq_zero_iff _ b.injective

end Attachment
end
end WildKnot
