import Quadrisecants.GridSpaceFilling
import Quadrisecants.MeshDegree
import Quadrisecants.ComplementDegrees

/-! Evaluation of a two-dimensional homology class by the values of an
ambient filling. The point isomorphisms are natural and normalized by
the constant function one on every compact set. -/
namespace Quadrisecants.LiftedSplit.Grid.Dyadic
open Set
noncomputable section

variable {C : GridComplex} {K L : Set Space}

def Evaluates (w : C.two.groups.H Kᶜ) (f : K → ℤ) : Prop :=
  ∃ c : C.two.Z Kᶜ, C.two.mk _ c = w ∧ Tracks c.val f

variable (d : Dyadic C) {w w' : C.two.groups.H Kᶜ} {f g : K → ℤ}

theorem Evaluates.zero_iff (h : Evaluates w f) (d : Dyadic C) :
    w = 0 ↔ f = 0 := by
  obtain ⟨c,rfl,hc⟩ := h
  exact (C.two.mk_zero_iff c).trans (hc.zero_iff d)

theorem Evaluates.unique (h : Evaluates w f) (h' : Evaluates w g) (d : Dyadic C) :
    f = g := by
  obtain ⟨c,rfl,hc⟩ := h
  obtain ⟨b,e,hb⟩ := h'
  exact sub_eq_zero.mp (((hc.sub hb).zero_iff d).mp ((C.two.mk_eq_iff c b).mp e.symm))

theorem Evaluates.add (h : Evaluates w f) (h' : Evaluates w' g) :
    Evaluates (w+w') (f+g) := by
  obtain ⟨c,rfl,hc⟩ := h
  obtain ⟨b,rfl,hb⟩ := h'
  exact ⟨c+b,map_add _ _ _,hc.add hb⟩

theorem Evaluates.res (h : Evaluates w f) (s : L ⊆ K) :
    Evaluates (C.two.groups.res s w) (fun x : L => f ⟨x,s x.property⟩) := by
  obtain ⟨c,rfl,hc⟩ := h
  exact ⟨⟨c.val,C.two.monoZ (compl_subset_compl.mpr s) c.property⟩,
    (C.two.map_mk (compl_subset_compl.mpr s) c).symm,hc.restrict s⟩

include d in
theorem evaluates (w : C.two.groups.H Kᶜ) : ∃ f : K → ℤ, Evaluates w f := by
  obtain ⟨c,rfl⟩ := C.two.mk_surjective _ w
  obtain ⟨f,hf⟩ := d.tracks c
  exact ⟨f,c,rfl,hf⟩

def value (d : Dyadic C) (K : Set Space) : C.two.groups.H Kᶜ →+ (K → ℤ) where
  toFun w := (d.evaluates w).choose
  map_zero' := ((d.evaluates (K := K) 0).choose_spec.zero_iff d).mp rfl
  map_add' w w' := (d.evaluates _).choose_spec.unique
    ((d.evaluates w).choose_spec.add (d.evaluates w').choose_spec) d

theorem value_spec (w : C.two.groups.H Kᶜ) : Evaluates w (d.value K w) :=
  (d.evaluates w).choose_spec

theorem value_res (s : L ⊆ K) (w : C.two.groups.H Kᶜ) (x : L) :
    d.value L (C.two.groups.res s w) x = d.value K w ⟨x,s x.property⟩ :=
  congrFun ((d.value_spec _).unique ((d.value_spec w).res s) d) x

theorem value_injective (K : Set Space) : Function.Injective (d.value K) := by
  intro a b e
  apply sub_eq_zero.mp
  apply ((d.value_spec (a-b)).zero_iff d).mpr
  rw [map_sub,e,sub_self]

theorem value_locally_constant (w : C.two.groups.H Kᶜ) :
    IsLocallyConstant (d.value K w) := by
  obtain ⟨_,_,h⟩ := d.value_spec w
  exact h.locally_constant

theorem value_onto (hk : IsCompact K) (hf : IsLocallyConstant f) :
    ∃ w : C.two.groups.H Kᶜ, d.value K w = f := by
  obtain ⟨z,h⟩ := Tracks.exists_of_function hk hf
  let c : C.two.Z Kᶜ := ⟨z,h.cycle d⟩
  exact ⟨C.two.mk _ c,(d.value_spec _).unique ⟨c,rfl,h⟩ d⟩

def pointHom (d : Dyadic C) (x : Space) : C.two.groups.H {x}ᶜ →+ ℤ where
  toFun w := d.value {x} w ⟨x,rfl⟩
  map_zero' := congrFun (map_zero (d.value {x})) _
  map_add' _ _ := congrFun (map_add (d.value {x}) _ _) _

def point (d : Dyadic C) (x : Space) : C.two.groups.H {x}ᶜ ≃+ ℤ :=
  AddEquiv.ofBijective (d.pointHom x) (by
    constructor
    · intro a b h
      apply d.value_injective
      funext y
      have eq : y = (⟨x,rfl⟩ : ↥({x} : Set Space)) := Subtype.ext y.property
      rw [eq]
      exact h
    · intro z
      obtain ⟨w,h⟩ := d.value_onto (isCompact_singleton (x := x)) (IsLocallyConstant.const z)
      exact ⟨w,congrFun h ⟨x,rfl⟩⟩)

theorem point_res (w : C.two.groups.H Kᶜ) (x : Space) (hx : x ∈ K) :
    d.point x (C.two.groups.res (singleton_subset_iff.mpr hx) w) =
      d.value K w ⟨x,hx⟩ :=
  d.value_res (singleton_subset_iff.mpr hx) w ⟨x,rfl⟩

theorem big (hk : IsCompact K) : ∃ w : C.two.groups.H Kᶜ, ∀ x (hx : x ∈ K),
    d.point x (C.two.groups.res (singleton_subset_iff.mpr hx) w) = 1 := by
  obtain ⟨w,h⟩ := d.value_onto hk (IsLocallyConstant.const 1)
  exact ⟨w,fun x hx => (d.point_res w x hx).trans (congrFun h _)⟩

include d in
theorem empty : Subsingleton (C.two.groups.H ∅ᶜ) := by
  constructor
  intro a b
  apply d.value_injective
  exact funext fun x => False.elim x.property

include d in
theorem injective_boundary : Function.Injective C.d₃ := by
  intro a b
  induction a, b using Filter.Germ.inductionOn₂ with
  | _ u v =>
    intro h
    rw [d.d₃,d.d₃] at h
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [Filter.Germ.coe_eq.mp h] with n hn
    exact boundary_injective hn

def degrees (d : Dyadic C) (inj : Function.Injective C.d₃ := d.injective_boundary) :
    Quadrisecants.Complement.Degrees C.two.groups where
  point := d.point
  big := d.big
  localZero := Mesh.model_localZero _ _ _ _
  sep := C.separated inj
  empty := d.empty
  glue := C.glue

end
end Quadrisecants.LiftedSplit.Grid.Dyadic
