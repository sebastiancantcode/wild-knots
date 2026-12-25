module

public import WildKnot.Linearity

@[expose] public section

/-!
# Laurent chains supported on a set of simplices

Support restrictions have their literal coefficientwise meaning in the completion.
The two-set sequence is algebraically exact and the splitting by assignment of each
simplex to one side preserves every filtration bound. No bound on the number of
simplices or cofaces is needed.
-/

namespace WildKnot.Chains
noncomputable section

variable {ι κ : Type*} (w : ι → ℝ) (U V : Set ι)

/-- Chains on a subset, viewed in the ambient completed space. -/
def supported : Submodule Coeff (space w) where
  carrier := {x | ∀ i, i ∉ U → x.val i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy i hi
    change x.val i + y.val i = 0
    rw [hx i hi, hy i hi, add_zero]
  smul_mem' := by
    intro c x hx i hi
    change c * x.val i = 0
    rw [hx i hi, mul_zero]

theorem supported_mono {U V : Set ι} (h : U ⊆ V) :
    supported w U ≤ supported w V :=
  fun _ hx i hi => hx i (fun hu => hi (h hu))

/-- Intrinsic and ambient definitions of the chains on U agree. -/
def restrictEquiv :
    supported w U ≃ₗ[Coeff] space (fun i : U => w i.val) := by
  classical
  let extend (x : U → Coeff) (i : ι) := if h : i ∈ U then x ⟨i,h⟩ else 0
  have he (x : space (fun i : U => w i.val)) : extend x.val ∈ space w := by
    intro a
    apply ((x.property a).image Subtype.val).subset
    rintro i ⟨hn,hl⟩
    by_cases hi : i ∈ U
    · rw [show extend x.val i = x.val ⟨i,hi⟩ by simp [extend,hi]] at hn hl
      exact ⟨⟨i,hi⟩,⟨hn,hl⟩,rfl⟩
    · exact (hn (by simp [extend,hi])).elim
  refine {
    toFun := fun x => ⟨fun i => x.val.val i.val, fun a =>
      (x.val.property a).preimage (Set.injOn_of_injective Subtype.val_injective)⟩
    invFun := fun x => ⟨⟨_,he x⟩, fun i hi => by
      change extend x.val i = 0
      simp [extend,hi]⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change extend (fun i => x.val.val i.val) i = x.val.val i
    by_cases hi : i ∈ U
    · simp [extend,hi]
    · simp [extend,hi,x.property i hi]
  · intro x
    apply Subtype.ext
    funext i
    change extend x.val i.val = _
    simp [extend]

/-- A finite subcomplex has exactly its ordinary chain space. -/
def finiteEquiv (h : U.Finite) : supported w U ≃ₗ[Coeff] (U → Coeff) := by
  let : Fintype U := h.fintype
  exact (restrictEquiv w U).trans
    { toFun := Subtype.val
      invFun := fun x => ⟨x,fun _ => Set.toFinite _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem supported_finite (h : U.Finite) : Module.Finite Coeff (supported w U) := by
  let : Fintype U := h.fintype
  exact Module.Finite.equiv (finiteEquiv w U h).symm

/-- Discard all simplices outside U. -/
def keep : space w →ₗ[Coeff] supported w U where
  toFun x := by
    have h : U.indicator x.val ∈ space w := by
      intro a
      apply (x.property a).subset
      rintro i ⟨hn,hl⟩
      by_cases hi : i ∈ U
      · rw [Set.indicator_of_mem hi] at hn hl
        exact ⟨hn,hl⟩
      · exact (hn (Set.indicator_of_notMem hi _)).elim
    exact ⟨⟨_,h⟩, fun _ hi => Set.indicator_of_notMem hi _⟩
  map_add' x y := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change U.indicator (x.val+y.val) i = U.indicator x.val i + U.indicator y.val i
    by_cases hi : i ∈ U <;> simp [hi]
  map_smul' c x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change U.indicator (c • x.val) i = c • U.indicator x.val i
    by_cases hi : i ∈ U <;> simp [hi]

theorem keep_weight (x : space w) {a : ℝ} (ha : coordinates w x ∈ filtration w a) :
    coordinates w (keep w U x).val ∈ filtration w a := by
  rw [mem_filtration_iff] at ha ⊢
  intro i hi
  have hm : i ∈ U := by_contra fun h => hi ((keep w U x).property i h)
  change U.indicator x.val i ≠ 0 at hi
  change a ≤ w i + ((U.indicator x.val i).order : ℝ)
  rw [Set.indicator_of_mem hm] at hi ⊢
  exact ha _ hi

/-- The signed diagonal from the intersection. -/
def diagonal : supported w (U ∩ V) →ₗ[Coeff] supported w U × supported w V :=
  (Submodule.inclusion (supported_mono w Set.inter_subset_left)).prod
    { toFun := fun x => -Submodule.inclusion (supported_mono w Set.inter_subset_right) x
      map_add' := fun x y => Subtype.ext (neg_add x.val y.val)
      map_smul' := fun c x => Subtype.ext (smul_neg c x.val).symm }

/-- Add the two chains, with common simplices identified in the ambient space. -/
def glue : (supported w U × supported w V) →ₗ[Coeff] supported w (U ∪ V) :=
  (Submodule.inclusion (supported_mono w Set.subset_union_left)).coprod
    (Submodule.inclusion (supported_mono w Set.subset_union_right))

theorem diagonal_injective : Function.Injective (diagonal w U V) :=
  fun _ _ h => Subtype.ext (congrArg (fun z => z.1.val) h)

theorem exact_support : Function.Exact (diagonal w U V) (glue w U V) := by
  rintro ⟨x,y⟩
  constructor
  · intro h
    have e : x.val + y.val = 0 := congrArg Subtype.val h
    have hx : x.val ∈ supported w (U ∩ V) := by
      intro i hi
      by_cases hu : i ∈ U
      · rw [eq_neg_of_add_eq_zero_left e]
        change -y.val.val i = 0
        rw [y.property i (fun hv => hi ⟨hu,hv⟩), neg_zero]
      · exact x.property i hu
    exact ⟨⟨x.val,hx⟩,Prod.ext rfl (Subtype.ext (eq_neg_of_add_eq_zero_right e).symm)⟩
  · rintro ⟨p,hp⟩
    rw [← hp]
    exact Subtype.ext (add_neg_cancel p.val)

/-- The diagonal/sum sequence splits in each degree. The splitting preserves
the filtration but need not commute with the differential. -/
theorem glue_split (x : supported w (U ∪ V)) :
    glue w U V (keep w U x.val, (Submodule.inclusion (supported_mono w Set.sdiff_subset)) (keep w (V \ U) x.val)) = x := by
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change U.indicator x.val.val i + (V \ U).indicator x.val.val i = x.val.val i
  by_cases hu : i ∈ U
  · simp [hu]
  by_cases hv : i ∈ V
  · simp [hu,hv]
  · simp [hu,hv,x.property i (by simp [hu,hv])]

theorem glue_surjective : Function.Surjective (glue w U V) := by
  intro x
  exact ⟨_,glue_split w U V x⟩

variable {w} {v : κ → ℝ} {a : ℝ} (A : Operator w v a)

/-- An incidence condition on the individual columns suffices for completed chains. -/
theorem Operator.maps_supported {S : Set ι} {T : Set κ}
    (h : ∀ i ∈ S, ∀ j, A.entry i j ≠ 0 → j ∈ T)
    {x : space w} (hx : x ∈ supported w S) : A.linear x ∈ supported v T := by
  intro j hj
  apply HahnSeries.ext
  funext n
  change (atIndex v j (A.act (coordinates w x))).coeff n = (0 : Coeff).coeff n
  rw [at_coeff, Operator.act, TauCeti.NovikovModule.kernelMap_apply_val, HahnSeries.coeff_zero]
  apply finsum_eq_zero_of_forall_eq_zero
  rintro ⟨i,m⟩
  by_cases hi : i ∈ S
  · have he : A.entry i j = 0 := by_contra fun hn => hj (h i hi j hn)
    simp [Operator.matrix,he]
  · change (x.val i).coeff m * _ = _
    rw [hx i hi,HahnSeries.coeff_zero,zero_mul]

end
end WildKnot.Chains
