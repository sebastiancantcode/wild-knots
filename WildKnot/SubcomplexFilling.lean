module

public import WildKnot.Subcomplex
public import WildKnot.ReadBound

@[expose] public section

/-!
# Recovering the splitting from fillings on a union

The complexes in degrees one and two overlap at the same twisted boundary.
Controlled filling in both degrees gives the Mayer–Vietoris isomorphism on
the intersection. The projection can then be computed by keeping only cells
of the first piece of any filling and taking the class of their boundary.
-/

namespace WildKnot.Chains.FillingData
noncomputable section

/-- A cover in degrees zero through three, with filling data for the top
degree as well. The common boundary has the same entries in both complexes. -/
structure Cover (D : FillingData) where
  U : D.cells.Part
  V : D.cells.Part
  full₂ : ∀ i, i ∈ U.S₂ ∪ V.S₂
  I₃ : Type
  w₃ : I₃ → ℝ
  d₃ : Operator w₃ D.w 0
  k₃ : I₃ → D.upper → ℤ
  H₃ : Operator D.w w₃ (-(3/8))
  K₂ : Operator D.v D.w (-(3/8))
  square₃ : ∀ i, D.boundary ((d₃.twist k₃).act (gen w₃ i)) = 0
  contract₂ : ∀ i, d₃.act (H₃.act (gen D.w i)) + K₂.act (D.d.act (gen D.w i)) = gen D.w i
  U₃ : Set I₃
  V₃ : Set I₃
  faceU : ∀ i ∈ U₃, ∀ j, (d₃.twist k₃).entry i j ≠ 0 → j ∈ U.S₂
  faceV : ∀ i ∈ V₃, ∀ j, (d₃.twist k₃).entry i j ≠ 0 → j ∈ V.S₂
  full₃ : ∀ i, i ∈ U₃ ∪ V₃

namespace Cover
variable {D : FillingData} (C : Cover D)

def upper : FillingData where
  upper := C.I₃
  middle := D.upper
  lower := D.middle
  w := C.w₃
  v := D.w
  u := D.v
  d := C.d₃
  b := D.d
  H := C.H₃
  K := C.K₂
  k := C.k₃
  l := D.k
  sq := C.square₃
  contract := C.contract₂

abbrev W := C.U.inter C.V
abbrev X := C.U.union C.V

theorem exact₁ : Function.Exact C.X.complex.d₂ C.X.complex.d₁ := by
  intro x
  constructor
  · intro hx
    have h : D.cells.d₁.linear x.val = 0 := congrArg Subtype.val hx
    obtain ⟨p,hp⟩ := (D.exact_laurent _).mp h
    exact ⟨⟨p,fun i hi => (hi (C.full₂ i)).elim⟩,Subtype.ext hp⟩
  · rintro ⟨p,rfl⟩
    exact C.X.complex.sq p

theorem lift₂ (x : C.X.complex.C₂) (hx : C.X.complex.d₂ x = 0) :
    ∃ y, (C.U.complex.prod C.V.complex).d₂ y = 0 ∧ (C.U.toUnion C.V).f₂ y = x := by
  have hz : C.upper.cells.d₁.linear x.val = 0 := congrArg Subtype.val hx
  obtain ⟨p,hp⟩ := (C.upper.exact_laurent _).mp hz
  obtain ⟨⟨u,v⟩,he⟩ := glue_surjective C.w₃ C.U₃ C.V₃
    ⟨p,fun i hi => (hi (C.full₃ i)).elim⟩
  have he' : u.val + v.val = p := congrArg Subtype.val he
  let d := C.upper.cells.d₂
  let a : C.U.complex.C₂ := ⟨d.linear u.val,d.maps_supported C.faceU u.property⟩
  let b : C.V.complex.C₂ := ⟨d.linear v.val,d.maps_supported C.faceV v.property⟩
  refine ⟨(a,b), Prod.ext (Subtype.ext (C.upper.cells.square _))
    (Subtype.ext (C.upper.cells.square _)), ?_⟩
  apply Subtype.ext
  change d.linear u.val + d.linear v.val = x.val
  exact (map_add d.linear u.val v.val).symm.trans ((congrArg d.linear he').trans hp)

/-- The algebraic splitting furnished by controlled fillings. -/
def split : C.W.H₁ ≃ₗ[Coeff] C.U.H₁ × C.V.H₁ :=
  (C.U.short C.V).splitEquiv C.exact₁ C.lift₂

variable {m : ℕ} (e : C.W.H₁ ≃ₗ[Coeff] Vec m)

/-- The signed interior map on homology in boundary coordinates. -/
def interior : Vec m →ₗ[Coeff] C.V.H₁ :=
  (LinearMap.snd Coeff _ _).comp (C.split.toLinearMap.comp e.symm.toLinearMap)

theorem interior_surjective : Function.Surjective (C.interior e) := by
  intro y
  refine ⟨e (C.split.symm (0,y)),?_⟩
  change (C.split (e.symm (e (C.split.symm (0,y))))).2 = y
  rw [e.symm_apply_apply,C.split.apply_symm_apply]

/-- Projection onto the kernel of the exterior restriction along the kernel
of the interior restriction. -/
def projection : Vec m →ₗ[Coeff] Vec m :=
  e.toLinearMap.comp (C.split.symm.toLinearMap.comp
    ((LinearMap.inr Coeff _ _).comp (C.interior e)))

theorem split_projection (x : Vec m) :
    C.split (e.symm (C.projection e x)) = (0,C.interior e x) := by
  change C.split (e.symm (e (C.split.symm (0,C.interior e x)))) = _
  rw [e.symm_apply_apply,C.split.apply_symm_apply]

theorem idempotent (x : Vec m) : C.projection e (C.projection e x) = C.projection e x := by
  have h : C.interior e (C.projection e x) = C.interior e x :=
    (congrArg Prod.snd (C.split_projection e x) : (C.split (e.symm (C.projection e x))).2 = _)
  change e (C.split.symm (0,C.interior e (C.projection e x))) = _
  rw [h]
  rfl

theorem ker_eq : LinearMap.ker (C.interior e) = LinearMap.ker (C.projection e) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    change e (C.split.symm (0,C.interior e x)) = 0
    rw [h, show ((0,0) : C.U.H₁ × C.V.H₁) = 0 from rfl, map_zero,map_zero]
  · intro h
    have he := C.split_projection e x
    rw [h,map_zero,map_zero] at he
    exact congrArg Prod.snd he.symm

/-- A cycle on the overlap as a chain on the full space. -/
def forgetCycle : C.W.complex.cycles →ₗ[Coeff] space D.v :=
  (supported D.v C.W.S₁).subtype.comp C.W.complex.cycles.subtype

theorem forget_inj : Function.Injective C.forgetCycle :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

/-- Extend the map taking an overlap cycle to its class to the full degree-one
space. The choice of extension does not affect its values on such cycles. -/
def classMap : space D.v →ₗ[Coeff] Vec m :=
  (e.toLinearMap.comp C.W.complex.boundaries.mkQ).comp
    (C.forgetCycle.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr C.forget_inj)).choose

theorem classMap_cycle (x : C.W.complex.C₁) (hx : C.W.complex.d₁ x = 0) :
    C.classMap e x.val = e (C.W.complex.cls x hx) := by
  let a : C.W.complex.cycles := ⟨x,hx⟩
  let h := C.forgetCycle.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr C.forget_inj)
  have h' : h.choose x.val = a := DFunLike.congr_fun h.choose_spec a
  change e (C.W.complex.boundaries.mkQ (h.choose x.val)) = _
  rw [h']
  rfl

/-- On exterior two-chains the readout is linear, without assuming the input is
part of a filling. -/
def readout : supported D.w C.U.S₂ →ₗ[Coeff] Vec m :=
  (C.classMap e).comp (D.cells.d₂.linear.domRestrict (supported D.w C.U.S₂))

/-- Cycle representative of each boundary class. -/
def representative (x : Vec m) : C.W.complex.C₁ :=
  (C.W.complex.represent (e.symm x)).choose

theorem representative_cycle (x : Vec m) : C.W.complex.d₁ (C.representative e x) = 0 :=
  (C.W.complex.represent (e.symm x)).choose_spec.choose

theorem representative_class (x : Vec m) :
    C.W.complex.cls (C.representative e x) (C.representative_cycle e x) = e.symm x :=
  (C.W.complex.represent (e.symm x)).choose_spec.choose_spec

def z (x : Vec m) : Expanded D.v := coordinates D.v (C.representative e x).val

theorem cycle (x : Vec m) : D.nextMap (C.z e x) = 0 := by
  have h : (D.b.twist D.l).linear (C.representative e x).val = 0 :=
    congrArg Subtype.val (C.representative_cycle e x)
  have hc := congrArg (coordinates D.u) h
  exact ((D.b.twist D.l).coordinates_linear (C.representative e x).val).symm.trans (hc.trans (map_zero _))

/-- The components of the splitting on a representative cycle. -/
theorem split_cls (x : C.W.complex.C₁) (hx : C.W.complex.d₁ x = 0) :
    C.split (C.W.complex.cls x hx) =
      (C.U.complex.cls (((C.U.fromInter C.V).f₁ x).1)
        (congrArg Prod.fst ((C.U.fromInter C.V).cycle hx)),
       C.V.complex.cls (((C.U.fromInter C.V).f₁ x).2)
        (congrArg Prod.snd ((C.U.fromInter C.V).cycle hx))) := by
  rfl

/-- Splitting the filling into an exterior and an interior part suffices
to detect the projected class. -/
theorem recover_parts (x : Vec m) (a : C.U.complex.C₂) (b : C.V.complex.C₂)
    (h : D.cells.d₂.linear (a.val + b.val) = (C.representative e x).val) :
    C.readout e a = C.projection e x := by
  let t := C.representative e x
  let y : C.U.complex.C₁ := C.U.complex.d₂ a
  have eq : y.val + (C.V.complex.d₂ b).val = t.val :=
    (map_add D.cells.d₂.linear a.val b.val).symm.trans h
  have hv : y.val ∈ supported D.v C.V.S₁ := by
    have ht : t.val ∈ supported D.v C.V.S₁ :=
      supported_mono D.v Set.inter_subset_right t.property
    have hb : (C.V.complex.d₂ b).val ∈ supported D.v C.V.S₁ :=
      (C.V.complex.d₂ b).property
    exact (eq_sub_of_add_eq eq).symm ▸ (supported D.v C.V.S₁).sub_mem ht hb
  let c : C.W.complex.C₁ := ⟨y.val, fun i hi => by
    by_cases hu : i ∈ C.U.S₁
    · exact hv i (fun h' => hi ⟨hu,h'⟩)
    · exact y.property i hu⟩
  have hc : C.W.complex.d₁ c = 0 := Subtype.ext (D.cells.square a.val)
  change C.classMap e c.val = C.projection e x
  rw [C.classMap_cycle e c hc]
  apply e.symm.injective
  apply C.split.injective
  rw [e.symm_apply_apply, C.split_projection e x]
  have he : C.interior e x = (C.split (C.W.complex.cls t (C.representative_cycle e x))).2 := by
    rw [show C.W.complex.cls t _ = e.symm x from C.representative_class e x]
    rfl
  rw [he, C.split_cls, C.split_cls]
  apply Prod.ext
  · exact (C.U.complex.cls_zero _).mpr ⟨a,rfl⟩
  · apply (C.V.complex.cls_eq _ _).mpr
    refine ⟨b,Subtype.ext ?_⟩
    change (C.V.complex.d₂ b).val = -y.val - -t.val
    rw [← eq]
    abel

/-- The additive exterior readout in expanded coordinates. -/
def read : Expanded D.w →+ Vec m :=
  (C.readout e).toAddMonoidHom.comp
    ((keep D.w C.U.S₂).toAddMonoidHom.comp (coordinates D.w).symm.toAddMonoidHom)

/-- For every filling, the readout is the projected boundary class. -/
theorem recover (x : Vec m) (p : Expanded D.w) (h : D.boundary p = C.z e x) :
    C.read e p = C.projection e x := by
  let q := (coordinates D.w).symm p
  have hq : (D.d.twist D.k).linear q = (C.representative e x).val := by
    apply (coordinates D.v).injective
    rw [Operator.coordinates_linear,show coordinates D.w q = p from
      (coordinates D.w).apply_symm_apply p]
    exact h
  let x' : C.X.complex.C₂ := ⟨q,fun i hi => (hi (C.full₂ i)).elim⟩
  let b := Submodule.inclusion (supported_mono D.w
    (show C.V.S₂ \ C.U.S₂ ⊆ C.V.S₂ from Set.sdiff_subset))
    (keep D.w (C.V.S₂ \ C.U.S₂) q)
  have eq : (keep D.w C.U.S₂ q).val + b.val = q :=
    congrArg Subtype.val (glue_split D.w C.U.S₂ C.V.S₂ x')
  exact C.recover_parts e x (keep D.w C.U.S₂ q) b
    ((congrArg (D.d.twist D.k).linear eq).trans hq)

/-- Only the exterior two-simplices influence the value of the readout. -/
theorem depends (p c : Expanded D.w)
    (h : Set.EqOn (collect D.w c) (collect D.w p) C.U.S₂) : C.read e c = C.read e p := by
  have e₀ : keep D.w C.U.S₂ ((coordinates D.w).symm c) =
      keep D.w C.U.S₂ ((coordinates D.w).symm p) := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    let E : Set D.upper := C.U.S₂
    change E.indicator (collect D.w c) i = E.indicator (collect D.w p) i
    by_cases hi : i ∈ E
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]
      exact h hi
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]
  exact congrArg (C.readout e) e₀

/-- A finite exterior gives a finite loss bound for all coordinates. -/
def loss (hE : C.U.S₂.Finite) : ℝ :=
  (read_bound (w := D.w) hE (C.readout e)).choose

theorem read_estimate (hE : C.U.S₂.Finite) (p : Expanded D.w) (a : ℝ)
    (h : p ∈ filtration D.w a) (i : Fin m) (hn : C.read e p i ≠ 0) :
    a - C.loss e hE ≤ ((C.read e p i).order : ℝ) :=
  (read_bound (w := D.w) hE (C.readout e)).choose_spec p a h i hn

/-- Build the local test object with any chosen larger uniform bound. -/
def testAt (hE : C.U.S₂.Finite) (L : ℝ) (hL : C.loss e hE ≤ L) :
    TestComplex (C.projection e) L where
  D := D
  z := C.z e
  cycle := C.cycle e
  readout := C.read e
  recover := C.recover e
  read_bound p a h i hn := (sub_le_sub_left hL a).trans (C.read_estimate e hE p a h i hn)
  E := C.U.S₂
  finite := hE
  depends := C.depends e

def test (hE : C.U.S₂.Finite) : TestComplex (C.projection e) (C.loss e hE) :=
  C.testAt e hE _ le_rfl

end Cover
end
end WildKnot.Chains.FillingData
