module

public import WildKnot.Subcomplex
public import WildKnot.EnergyProduct

@[expose] public section

/-!
# A closed-range map onto supported cycles

Adjoin representatives of a basis of the first homology to the boundary
operator, projecting arbitrary input columns onto the subcomplex. The
resulting continuous map has closed image, precisely the supported cycles.
The extra coordinates of every preimage recover the homology class.
-/

open TauCeti HahnSeries

namespace WildKnot.Chains
noncomputable section

variable {ι : Type} (w : ι → ℝ) (S : Set ι)

/-- Project onto a set of cells in expanded coordinates. -/
def retain : Expanded w →+ Expanded w where
  toFun p := coordinates w (keep w S ((coordinates w).symm p)).val
  map_zero' := by simp
  map_add' _ _ := by simp

theorem retain_continuous : Continuous (retain w S) := by
  have hs : Shifts (filtration w) (filtration w) (retain w S) 0 := by
    intro a p hp
    rw [add_zero]
    exact keep_weight w S _ (by simpa using hp)
  exact hs.continuous (energy _) (energy _)

@[simp] theorem keep_self (x : supported w S) : keep w S x.val = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change S.indicator x.val.val i = x.val.val i
  by_cases h : i ∈ S
  · exact Set.indicator_of_mem h _
  · exact (Set.indicator_of_notMem h _).trans (x.property i h).symm

/-- The unweighted model for a finite tuple of Laurent coefficients. -/
def vecWeight (m : ℕ) (_ : Fin m) : ℝ := 0

variable {m : ℕ}

def tuple (m : ℕ) : Expanded (vecWeight m) →+ Vec m where
  toFun p i := atIndex _ i p
  map_zero' := by ext i; simp
  map_add' _ _ := by ext i; simp

theorem tuple_surj : Function.Surjective (tuple m) := by
  intro x
  let a : space (vecWeight m) := ⟨x,fun _ => Set.toFinite _⟩
  exact ⟨coordinates _ a,funext fun i => at_coord i a⟩

theorem tuple_bound (p : Expanded (vecWeight m)) {a : ℝ} (hp : p ∈ filtration _ a)
    (i : Fin m) (hi : tuple m p i ≠ 0) : a ≤ ((tuple m p i).order : ℝ) := by
  have h := (weight_iff _ _).mp hp i hi
  rw [vecWeight,zero_add] at h
  exact h

theorem tuple_scalar (p : Expanded (vecWeight m)) (c : Coeff) :
    tuple m (scalar _ c p) = c • tuple m p :=
  funext fun i => at_scalar i c p

/-- Every linear map out of a finite tuple is continuous in the energy topology,
even if its columns have infinite support. -/
theorem tuple_continuous (f : Vec m →ₗ[Coeff] space w) :
    Continuous fun p => coordinates w (f (tuple m p)) := by
  let b (i : Fin m) : Vec m := Pi.single i 1
  have hs (x : Vec m) : x = ∑ i : Fin m, x i • b i := by
    funext j
    simp [b,Finset.sum_apply,Pi.single_apply]
  let g (i : Fin m) (p : Expanded (vecWeight m)) :=
    scalar w (tuple m p i) (coordinates w (f (b i)))
  have e : (fun p => coordinates w (f (tuple m p))) = fun p => ∑ i, g i p := by
    funext p
    conv_lhs => rw [hs (tuple m p)]
    simp [map_sum,g,scalar]
  rw [e]
  apply continuous_finsetSum
  intro i _
  let a : Expanded (vecWeight m) →+ Expanded unitWeight :=
    { toFun := fun p => coordinates unitWeight ⟨fun _ => tuple m p i,fun _ => Set.toFinite _⟩
      map_zero' := by simp; rfl
      map_add' := by
        intro p q
        rw [← map_add]
        apply congrArg (coordinates _)
        apply Subtype.ext
        funext j
        exact congrFun (map_add (tuple m) p q) i }
  have ha : Shifts (filtration (vecWeight m)) (filtration unitWeight) a 0 := by
    intro u p hp
    change coordinates _ _ ∈ _
    rw [add_zero,mem_filtration_iff]
    intro j hj
    rw [unitWeight,zero_add]
    exact tuple_bound p hp i hj
  have hv := (vary_cont (coordinates w (f (b i)))).comp (ha.continuous (energy _) (energy _))
  convert hv using 1
  funext p
  change _ = scalar w (atIndex unitWeight () (coordinates unitWeight _)) _
  rw [at_coord]

namespace Cells.Part

variable {D : Cells} (V : D.Part) (e : V.H₁ ≃ₗ[Coeff] Vec m)

/-- A fixed linear choice of cycle representatives. -/
def sectionMap : Vec m →ₗ[Coeff] V.complex.cycles :=
  (V.complex.boundaries.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))).choose.comp e.symm.toLinearMap

theorem section_cls (v : Vec m) :
    V.complex.cls (V.sectionMap e v).val (V.sectionMap e v).property = e.symm v :=
  DFunLike.congr_fun (V.complex.boundaries.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))).choose_spec (e.symm v)

def sectionChain : Vec m →ₗ[Coeff] space D.w₁ :=
  (supported D.w₁ V.S₁).subtype.comp (V.complex.cycles.subtype.comp (V.sectionMap e))

/-- The supported boundary plus a finite linear combination of representatives. -/
def cycleMap : Expanded D.w₂ × Expanded (vecWeight m) →+ Expanded D.w₁ where
  toFun p := coordinates D.w₁
    (D.d₂.linear (keep D.w₂ V.S₂ ((coordinates D.w₂).symm p.1)).val +
      V.sectionChain e (tuple m p.2))
  map_zero' := by simp
  map_add' x y := by simp; abel

theorem cycleMap_continuous : Continuous (V.cycleMap e) := by
  have hc := (D.d₂.continuous_act.comp ((retain_continuous D.w₂ V.S₂).comp continuous_fst)).add
    ((tuple_continuous D.w₁ (V.sectionChain e)).comp continuous_snd)
  convert hc using 1
  funext p
  rw [cycleMap, AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  rw [map_add,D.d₂.coordinates_linear]
  rfl

theorem cycleMap_scalar (c : Coeff) (x : Expanded D.w₂) (y : Expanded (vecWeight m)) :
    V.cycleMap e (scalar _ c x,scalar _ c y) = scalar _ c (V.cycleMap e (x,y)) := by
  change coordinates D.w₁
      (D.d₂.linear (keep D.w₂ V.S₂ ((coordinates D.w₂).symm (scalar _ c x))).val +
        V.sectionChain e (tuple m (scalar _ c y))) =
    coordinates D.w₁ (c • (coordinates D.w₁).symm (coordinates D.w₁ _))
  rw [tuple_scalar]
  simp only [scalar, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.symm_apply_apply,
    map_smul, Submodule.coe_smul_of_tower,smul_add]

theorem cycleMap_scale (n : ℤ) (x : Expanded D.w₂) (y : Expanded (vecWeight m)) :
    V.cycleMap e (scale _ n x,scale _ n y) = scale _ n (V.cycleMap e (x,y)) :=
  V.cycleMap_scalar e _ _ _

theorem cycleMap_eval (p : Expanded D.w₂ × Expanded (vecWeight m)) :
    V.cycleMap e p = coordinates D.w₁
      (V.complex.d₂ (keep D.w₂ V.S₂ ((coordinates D.w₂).symm p.1)) +
        (V.sectionMap e (tuple m p.2)).val).val := rfl

/-- Every supported cycle has such a decomposition. -/
theorem cycleMap_mem (x : V.complex.C₁) (hx : V.complex.d₁ x = 0) :
    coordinates D.w₁ x.val ∈ Set.range (V.cycleMap e) := by
  obtain ⟨q,hq⟩ := tuple_surj (e (V.complex.cls x hx))
  have hc := V.section_cls e (tuple m q)
  rw [hq,e.symm_apply_apply] at hc
  obtain ⟨y,hy⟩ := (V.complex.cls_eq _ _).mp hc.symm
  refine ⟨(coordinates D.w₂ y.val,q),?_⟩
  rw [V.cycleMap_eval]
  simp only [AddEquiv.symm_apply_apply, hq]
  erw [keep_self D.w₂ V.S₂ y,hy,sub_add_cancel]

/-- The extra coordinates are uniquely determined by the image. -/
theorem cycleMap_class (x : V.complex.C₁) (hx : V.complex.d₁ x = 0)
    (p : Expanded D.w₂ × Expanded (vecWeight m))
    (hp : V.cycleMap e p = coordinates D.w₁ x.val) :
    e (V.complex.cls x hx) = tuple m p.2 := by
  rw [V.cycleMap_eval] at hp
  have he : V.complex.d₂ (keep D.w₂ V.S₂ ((coordinates D.w₂).symm p.1)) +
      (V.sectionMap e (tuple m p.2)).val = x :=
    Subtype.ext ((coordinates D.w₁).injective hp)
  apply e.symm.injective
  rw [e.symm_apply_apply,← V.section_cls e]
  exact (V.complex.cls_eq _ _).mpr ⟨_,eq_sub_of_add_eq he⟩

/-- The range is an intersection of closed equalizers. -/
theorem cycleMap_closed : IsClosed (Set.range (V.cycleMap e)) := by
  have hr : Set.range (V.cycleMap e) =
      {z | retain D.w₁ V.S₁ z = z} ∩ {z | D.d₁.act z = 0} := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      rw [V.cycleMap_eval]
      let y : V.complex.C₁ := V.complex.d₂ (keep D.w₂ V.S₂ ((coordinates D.w₂).symm p.1)) +
        (V.sectionMap e (tuple m p.2)).val
      have hy : V.complex.d₁ y = 0 := by
        rw [show y = _ + _ from rfl,map_add]
        erw [V.complex.sq,zero_add]
        exact (V.sectionMap e _).property
      constructor
      · change coordinates D.w₁ (keep D.w₁ V.S₁
          ((coordinates D.w₁).symm (coordinates D.w₁ y.val))).val = _
        rw [AddEquiv.symm_apply_apply]
        exact congrArg (fun r : supported D.w₁ V.S₁ => coordinates D.w₁ r.val) (keep_self _ _ y)
      · change D.d₁.act (coordinates D.w₁ y.val) = 0
        rw [← D.d₁.coordinates_linear,show D.d₁.linear y.val = 0 from
          congrArg Subtype.val hy,map_zero]
    · rintro ⟨h₁,h₂⟩
      let y : V.complex.C₁ := keep D.w₁ V.S₁ ((coordinates D.w₁).symm z)
      have hy : coordinates D.w₁ y.val = z := h₁
      have hz : V.complex.d₁ y = 0 := by
        apply Subtype.ext
        change D.d₁.linear y.val = 0
        apply (coordinates D.w₀).injective
        rw [D.d₁.coordinates_linear,hy,map_zero]
        exact h₂
      rw [← hy]
      exact V.cycleMap_mem e y hz
  rw [hr]
  exact (isClosed_eq (retain_continuous _ _) continuous_id).inter
    (isClosed_eq D.d₁.continuous_act continuous_const)

end Cells.Part
end
end WildKnot.Chains
