module

public import WildKnot.PathBarCover
public import WildKnot.ClaspModel
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

/-!
# Cyclic covers of the clasp complement

Angular multiplication restricts to a covering of the pattern complement.
An explicit lift of a loop computes the shift in its initial sheet as the
angular winding number, reduced modulo the degree of the cover.
-/

namespace WildKnot.Clasp
open Topology Set TubeLift PathBar
open scoped Fin.CommRing
noncomputable section

namespace Cyclic
variable (r : ℕ) [NeZero r]

abbrev exterior := (range core)ᶜ

abbrev Upstairs (r : ℕ) := ↥(Lift.cover r ⁻¹' exterior)

theorem complement_lift :
    Lift.cover r ⁻¹' exterior = (range (Lift.curve tube.f tube.z r))ᶜ := by
  rw [Lift.full_preimage _ _ (NeZero.pos r)]
  rfl

theorem covering : IsCoveringMap (Lift.cover (Z := Standard.Disk) r) := by
  apply isLocalHomeomorph_iff_isCoveringMap.mp
  have h := (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero
    (1 : ℝ) r).isCoveringMap.isLocalHomeomorph
  intro p
  obtain ⟨u,hu,he⟩ := h p.1
  refine ⟨u.prod (OpenPartialHomeomorph.refl _), ⟨hu,trivial⟩,?_⟩
  funext x
  exact Prod.ext (congrFun he x.1) rfl

def projection : C(Upstairs r,Complement) :=
  ⟨exterior.restrictPreimage (Lift.cover r),
    ((covering r).restrictPreimage exterior).continuous⟩

theorem cov : IsCoveringMap (projection r) := (covering r).restrictPreimage exterior

def angle : C(Complement,Angle) := ⟨fun x => x.val.1, continuous_subtypeVal.fst⟩

def realRep (x : Angle) : ℝ := (AddCircle.equivIco (1 : ℝ) 0 x).val

@[simp] theorem coe_realRep (x : Angle) : (realRep x : Angle) = x :=
  AddCircle.coe_equivIco

def offset : Fin r →+ Angle :=
  ZMod.toAddCircle.comp (ZMod.finEquiv r).toAddMonoidHom

theorem offset_nat (m : ℕ) : offset r (m : Fin r) = ((m / (r : ℝ) : ℝ) : Angle) := by
  change ZMod.toAddCircle (ZMod.finEquiv r (m : Fin r)) = _
  rw [map_natCast, ZMod.toAddCircle_natCast]

theorem offset_int (m : ℤ) : offset r (m • (1 : Fin r)) = ((m / (r : ℝ) : ℝ) : Angle) := by
  change ZMod.toAddCircle (ZMod.finEquiv r (m • (1 : Fin r))) = _
  rw [map_zsmul, map_one, zsmul_one, ZMod.toAddCircle_intCast]

theorem kill_offset (j : Fin r) : r • offset r j = 0 := by
  rw [← map_nsmul, nsmul_eq_mul, (Fin.natCast_eq_zero.mpr (dvd_refl r)), zero_mul, map_zero]

def root (x : Angle) (j : Fin r) : Angle :=
  ((realRep x / (r : ℝ) : ℝ) : Angle) + offset r j

theorem projects (x : Angle) (j : Fin r) : r • root r x j = x := by
  rw [root,smul_add,Lift.cancel (NeZero.pos r),coe_realRep,kill_offset,add_zero]

theorem root_injective (x : Angle) : Function.Injective (root r x) := by
  intro i j h
  exact (ZMod.finEquiv r).injective
    (ZMod.toAddCircle_injective r (add_left_cancel h))

theorem root_surjective (x y : Angle) (h : r • y = x) : ∃ j, root r x j = y := by
  have h₀ : r • (y - ((realRep x / (r : ℝ) : ℝ) : Angle)) = 0 := by
    rw [smul_sub,h,Lift.cancel (NeZero.pos r),coe_realRep,sub_self]
  obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos r)).mp h₀
  refine ⟨(m : Fin r),?_⟩
  rw [mul_one] at hm
  rw [root,offset_nat,hm,add_sub_cancel]

def point (b : Complement) (j : Fin r) : projection r ⁻¹' {b} :=
  let y : Solid := (root r (angle b) j, b.val.2)
  have he : Lift.cover r y = b.val := Prod.ext (projects r (angle b) j) rfl
  ⟨⟨y, show Lift.cover r y ∈ exterior from he.symm ▸ (show b.val ∈ exterior from b.property)⟩,
    Subtype.ext he⟩

def index (b : Complement) : Fin r ≃ (projection r ⁻¹' {b}) :=
  Equiv.ofBijective (point r b) (by
    constructor
    · intro i j h
      exact root_injective r (angle b) (congrArg (fun y => y.val.val.1) h)
    · intro y
      have he : Lift.cover r y.val.val = b.val :=
        congrArg Subtype.val (show projection r y.val = b from y.property)
      obtain ⟨j,hj⟩ := root_surjective r (angle b) y.val.val.1 (congrArg Prod.fst he)
      have hs := congrArg Prod.snd he.symm
      exact ⟨j,Subtype.ext (Subtype.ext (Prod.ext hj hs))⟩)

variable {b : Complement}

def winding (g : Loops b) : ℤ :=
  AddCircle.windingNumber (FundamentalGroup.map angle b g.unop)

/-- A real lift of the angular component of the path representing the loop. -/
theorem exists_lift (g : Loops b) :
    ∃ f : C(unitInterval,ℝ), (∀ t, (f t : Angle) = angle (rep g t)) ∧
      f 0 = realRep (angle b) ∧ f 1 = realRep (angle b) + (winding g : ℝ) := by
  let q := (rep g).map angle.continuous
  let c := AddCircle.isCoveringMap_coe (1 : ℝ)
  let x := realRep (angle b)
  have hx : q.toContinuousMap 0 = (x : Angle) := q.source.trans (coe_realRep _).symm
  let f := c.liftPath q.toContinuousMap x hx
  have hf : (↑) ∘ f = q := c.liftPath_lifts _ _ _
  have h₀ : f 0 = x := c.liftPath_zero _ _ _
  refine ⟨f,fun t => congrFun hf t,h₀,?_⟩
  have h := AddCircle.windingNumber_eq_div q f hf
  have he : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) =
      FundamentalGroup.map angle b g.unop := by
    unfold q
    rw [Path.Homotopic.Quotient.mk_map, mk_rep]
    rfl
  change (AddCircle.windingNumber
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) : ℝ) = _ at h
  rw [he,div_one,h₀] at h
  rw [winding,h,add_sub_cancel]

/-- The shift in the fiber is the winding number of the base loop. -/
theorem monodromy (g : Loops b) (j : Fin r) :
    (cov r).monodromy g.unop.toPath (index r b j) =
      index r b (j + winding g • (1 : Fin r)) := by
  obtain ⟨f,hf,h₀,h₁⟩ := exists_lift g
  let y : unitInterval → Solid := fun t =>
    (((f t / (r : ℝ) : ℝ) : Angle) + offset r j, (rep g t).val.2)
  have hy : Continuous y :=
    (((AddCircle.continuous_mk' _).comp (f.continuous.div_const _)).add
      continuous_const).prodMk ((rep g).continuous.subtypeVal.snd)
  have he (t : unitInterval) : Lift.cover r (y t) = (rep g t).val := by
    refine Prod.ext ?_ rfl
    change r • (((f t / (r : ℝ) : ℝ) : Angle) + offset r j) = angle (rep g t)
    rw [smul_add,kill_offset,add_zero,Lift.cancel (NeZero.pos r),hf]
  have hmem (t : unitInterval) : y t ∈ Lift.cover r ⁻¹' exterior := by
    rw [mem_preimage,he]
    exact (rep g t).property
  let Γ : C(unitInterval,Upstairs r) := ⟨fun t => ⟨y t,hmem t⟩, hy.subtype_mk hmem⟩
  have hΓ : projection r ∘ Γ = rep g := funext fun t => Subtype.ext (he t)
  have hs : Γ 0 = (index r b j).val := by
    apply Subtype.ext
    change y 0 = (root r (angle b) j,b.val.2)
    unfold y
    rw [h₀,Path.source]
    rfl
  apply Subtype.ext
  rw [← mk_rep g,(cov r).monodromy_eq_apply_one hΓ hs]
  apply Subtype.ext
  change y 1 = (root r (angle b) (j + winding g • 1),b.val.2)
  unfold y
  rw [h₁,Path.target,root,add_div,AddCircle.coe_add,map_add,offset_int]
  rw [add_assoc,add_comm _ (offset r j)]

@[simp] theorem winding_one : winding (1 : Loops b) = 0 := by
  simp [winding,AddCircle.windingNumber]

@[simp] theorem winding_mul (g h : Loops b) : winding (g * h) = winding g + winding h := by
  simp [winding,AddCircle.windingNumber]
  exact add_comm _ _

@[simp] theorem winding_inv (g : Loops b) : winding g⁻¹ = -winding g := by
  simp [winding,AddCircle.windingNumber]

end Cyclic

end
end WildKnot.Clasp

namespace WildKnot.PathBar.Numbering
noncomputable section

/-- Numbering the fibers gives mutually inverse chain maps. -/
def comparison {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]
    {b : X} {r : ℕ} {p : C(Y,X)} {D : Fox.System (Loops b) r}
    (N : Numbering p D) (R : Routes b) :
    Clasp.Comparison (Total.complex p R D.χ) (Singular.complex R D) :=
  { forward := N.forward R
    backward := N.backward R
    left :=
      { h₀ := 0
        h₁ := 0
        eq₀ := by
          intro x
          rw [LinearMap.zero_apply,map_zero,add_zero]
          exact ((N.vMap R).symm_apply_apply x).symm
        eq₁ := by
          intro x
          rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,add_zero,add_zero]
          exact ((N.eMap R).symm_apply_apply x).symm }
    right :=
      { h₀ := 0
        h₁ := 0
        eq₀ := by
          intro x
          rw [LinearMap.zero_apply,map_zero,add_zero]
          exact ((N.vMap R).apply_symm_apply x).symm
        eq₁ := by
          intro x
          rw [LinearMap.zero_apply,LinearMap.zero_apply,map_zero,add_zero,add_zero]
          exact ((N.eMap R).apply_symm_apply x).symm } }

end
end WildKnot.PathBar.Numbering

namespace WildKnot.Clasp
open PathBar
noncomputable section

namespace Presentation
open Cyclic Fox Fox.Letter

variable (P : Presentation)

/-- Geometric calibration at the nine positive meridians. -/
def Calibrated : Prop :=
  ∀ a : Pattern.Arc, winding (P.iso (Link.word [pos a])) = countLetter true (pos a)

theorem winding_letter (h : P.Calibrated) (l : Letter) :
    winding (P.iso (Link.word [l])) = countLetter true l := by
  cases l with
  | pos a => exact h a
  | neg a =>
    rw [Link.negative,map_inv,winding_inv,h]
    simp only [countLetter]
    split <;> simp

theorem winding_word (h : P.Calibrated) (u : Word) :
    winding (P.iso (Link.word u)) = count true u := by
  induction u with
  | nil =>
    change winding (P.iso 1) = 0
    rw [map_one,winding_one]
  | cons l u ih =>
    rw [Link.word_cons l u,map_mul,winding_mul, P.winding_letter h,ih,count]

variable (r : ℕ) [NeZero r] (rev : Bool)

def numbering (h : P.Calibrated) : Numbering (projection r) (P.localSystem r rev) where
  cov := cov r
  index := index r P.base
  action j g := by
    obtain ⟨u,rfl⟩ := (P.presented r rev).onto g
    rw [monodromy,(P.presented r rev).action,sheet_cyclic]
    change index r P.base (j + winding (P.iso (Link.word u)) • (1 : Fin r)) = _
    rw [P.winding_word h]

/-- Singular chains in the complement of the lifted pattern. -/
abbrev total := Total.complex (projection r) P.routes (P.localSystem r rev).χ

def totalEquiv (h : P.Calibrated) :
    (P.total r rev).H₁ ≃ₗ[Coeff] Piece (cyclic r) rev :=
  (P.numbering r rev h).matrixEquiv P.routes (P.presented r rev)

theorem totalNonzero (h : P.Calibrated) : Nontrivial (P.total r rev).H₁ := by
  let := P.nonzero r rev
  exact ((P.numbering r rev h).equiv P.routes).toEquiv.nontrivial

/-- Comparison at chain level, using the lift with a given initial vertex. -/
def totalComparison (h : P.Calibrated) : Comparison (P.total r rev) (P.paths r rev) :=
  (P.numbering r rev h).comparison P.routes

end Presentation
end
end WildKnot.Clasp
