module

public import WildKnot.SubcomplexTransport

@[expose] public section

/-!
# Comparison of two completed subcomplexes in different frames

The two complexes may have different ambient sets of simplices. On each piece
the matching cells are bijective. Each frame change multiplies the corresponding
coordinate by a nonzero Laurent series. The boundedness hypothesis involves the
*combined* change in weight, including the valuation of the multiplier.
-/

namespace WildKnot.Chains

open HahnSeries
noncomputable section

variable {ι κ α β : Type} {w : ι → ℝ} {v : κ → ℝ}
    {w' : α → ℝ} {v' : β → ℝ} {U : Set ι} {V : Set κ} {U' : Set α} {V' : Set β}

/-- A frame comparison on an arbitrary set of simplices. -/
structure Gauge (w : ι → ℝ) (v : κ → ℝ) (U : Set ι) (V : Set κ) where
  index : U ≃ V
  factor : U → Coeff
  nonzero : ∀ i, factor i ≠ 0
  loss : ℝ
  bound : ∀ i, |v (index i).val + ((factor i).order : ℝ) - w i.val| ≤ loss

namespace Gauge
variable (g : Gauge w v U V)

def symm : Gauge v w V U where
  index := g.index.symm
  factor j := (g.factor (g.index.symm j))⁻¹
  nonzero j := inv_ne_zero (g.nonzero _)
  loss := g.loss
  bound j := by
    obtain ⟨i,rfl⟩ := g.index.surjective j
    rw [g.index.symm_apply_apply]
    have ho := order_mul (g.nonzero i) (inv_ne_zero (g.nonzero i))
    rw [mul_inv_cancel₀ (g.nonzero i), order_one] at ho
    have h : ((g.factor i)⁻¹.order : ℝ) = -((g.factor i).order : ℝ) := by
      exact_mod_cast (show (g.factor i)⁻¹.order = -(g.factor i).order by omega)
    rw [h, show w i.val + -((g.factor i).order : ℝ) - v (g.index i).val =
      -(v (g.index i).val + ((g.factor i).order : ℝ) - w i.val) by ring, abs_neg]
    exact g.bound i

/-- The diagonal multiplication after restricting to intrinsic simplex labels. -/
def relabel : space (fun i : U => w i.val) →ₗ[Coeff] space (fun j : V => v j.val) where
  toFun x := by
    let y (j : V) := g.factor (g.index.symm j) * x.val (g.index.symm j)
    have hy : y ∈ space (fun j : V => v j.val) := by
      intro a
      apply ((x.property (a + g.loss)).image g.index).subset
      intro j hj
      obtain ⟨i,rfl⟩ := g.index.surjective j
      obtain ⟨hn,hl⟩ := hj
      change v (g.index i).val + ((y (g.index i)).order : ℝ) < a at hl
      unfold y at hn hl
      rw [g.index.symm_apply_apply] at hn hl
      obtain ⟨hf,hx⟩ := mul_ne_zero_iff.mp hn
      rw [order_mul hf hx, Int.cast_add] at hl
      exact ⟨i,⟨hx,by
        change w i.val + ((x.val i).order : ℝ) < _
        linarith [(abs_le.mp (g.bound i)).1]⟩,rfl⟩
    exact ⟨y,hy⟩
  map_add' x y := Subtype.ext (funext fun j => mul_add _ _ _)
  map_smul' c x := Subtype.ext (funext fun j => mul_left_comm _ c _)

def act : supported w U →ₗ[Coeff] supported v V :=
  (restrictEquiv v V).symm.toLinearMap.comp (g.relabel.comp (restrictEquiv w U).toLinearMap)

theorem act_at (x : supported w U) (i : U) :
    (g.act x).val.val (g.index i).val = g.factor i * x.val.val i.val := by
  change ((restrictEquiv v V) (g.act x)).val (g.index i) = _
  rw [act, LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.apply_symm_apply]
  change g.factor (g.index.symm (g.index i)) * x.val.val (g.index.symm (g.index i)).val = _
  rw [g.index.symm_apply_apply]

theorem ext_on {x y : supported v V}
    (h : ∀ j : V, x.val.val j.val = y.val.val j.val) : x = y := by
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_cases hj : j ∈ V
  · exact h ⟨j,hj⟩
  · rw [x.property _ hj, y.property _ hj]

theorem symm_act (x : supported w U) : g.symm.act (g.act x) = x := by
  apply ext_on
  intro i
  have he := g.symm.act_at (g.act x) (g.index i)
  change (g.symm.act _).val.val (g.index.symm (g.index i)).val =
      (g.factor (g.index.symm (g.index i)))⁻¹ * (g.act x).val.val (g.index i).val at he
  rw [g.index.symm_apply_apply,g.act_at,inv_mul_cancel_left₀ (g.nonzero i)] at he
  exact he

theorem act_symm (x : supported v V) : g.act (g.symm.act x) = x := by
  apply ext_on
  intro j
  obtain ⟨i,rfl⟩ := g.index.surjective j
  have he := g.symm.act_at x (g.index i)
  change (g.symm.act x).val.val (g.index.symm (g.index i)).val =
      (g.factor (g.index.symm (g.index i)))⁻¹ * x.val.val (g.index i).val at he
  rw [g.index.symm_apply_apply] at he
  rw [g.act_at,he,mul_inv_cancel_left₀ (g.nonzero i)]

def equiv : supported w U ≃ₗ[Coeff] supported v V :=
  LinearEquiv.ofLinearMap g.act g.symm.act
    (LinearMap.ext g.act_symm) (LinearMap.ext g.symm_act)

theorem shift (x : supported w U) (a : ℝ)
    (ha : coordinates w x.val ∈ filtration w a) :
    coordinates v (g.act x).val ∈ filtration v (a - g.loss) := by
  rw [mem_filtration_iff] at ha ⊢
  intro j hj
  have hv : j ∈ V := by_contra fun hz => hj ((g.act x).property _ hz)
  obtain ⟨i,hi⟩ := g.index.surjective ⟨j,hv⟩
  have hi' : (g.index i).val = j := congrArg Subtype.val hi
  rw [← hi',g.act_at] at hj ⊢
  have hx := right_ne_zero_of_mul hj
  rw [order_mul (g.nonzero i) hx,Int.cast_add]
  linarith [ha _ hx,(abs_le.mp (g.bound i)).1]

/-- A simplex in the piece, taken with unit coefficient. -/
def simplex (w : ι → ℝ) (i : U) : supported w U :=
  ⟨atom w i.val,by
    classical
    intro j hj
    have h : j ≠ i.val := fun e => hj (e ▸ i.property)
    simp [atom_val,h]⟩

theorem act_simplex (i : U) :
    g.act (simplex w i) = g.factor i • simplex v (g.index i) := by
  classical
  apply ext_on
  intro j
  obtain ⟨k,rfl⟩ := g.index.surjective j
  rw [g.act_at]
  change g.factor k * (atom w i.val).val k.val =
    g.factor i * (atom v (g.index i).val).val (g.index k).val
  by_cases h : k = i
  · simp [h,atom_val]
  · have h₁ : k.val ≠ i.val := fun he => h (Subtype.ext he)
    have h₂ : (g.index k).val ≠ (g.index i).val := fun he => h (g.index.injective (Subtype.ext he))
    simp [atom_val,h₁,h₂]

/-- A bounded map of completions on pieces is determined by its Laurent columns. -/
theorem on_simplices {F G : supported w U →ₗ[Coeff] supported v V} {a b : ℝ}
    (hf : ∀ x t, coordinates w x.val ∈ filtration w t →
      coordinates v (F x).val ∈ filtration v (t - a))
    (hg : ∀ x t, coordinates w x.val ∈ filtration w t →
      coordinates v (G x).val ∈ filtration v (t - b))
    (h : ∀ i : U, F (simplex w i) = G (simplex w i))
    (x : supported w U) : F x = G x := by
  classical
  have close (t : ℝ) : coordinates v (F x - G x).val ∈ filtration v t := by
    let c := t + max a b
    let S := low w x.val.val c
    have hs : S.Finite := x.val.property c
    have su : S ⊆ U := fun j hj => by_contra fun e => hj.1 (x.property _ e)
    let y : supported w U := Submodule.inclusion (supported_mono w su) (keep w S x.val)
    have hy : F y = G y := by
      let := hs.fintype
      have ey : y = ∑ i : S, y.val.val i.val • simplex w (⟨i.val, su i.property⟩ : U) := by
        apply Subtype.ext
        rw [Submodule.coe_sum]
        exact decompose hs y.val (fun i hi => by_contra fun e =>
          hi ((keep w S x.val).property _ e))
      rw [ey,map_sum,map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]
    have hc : coordinates w (x-y).val ∈ filtration w c := by
      rw [mem_filtration_iff]
      intro i
      change x.val.val i - S.indicator x.val.val i ≠ 0 →
        c ≤ w i + ((x.val.val i - S.indicator x.val.val i).order : ℝ)
      by_cases hi : i ∈ S
      · simp [hi]
      · rw [Set.indicator_of_notMem hi,sub_zero]
        exact fun hn => le_of_not_gt fun hl => hi ⟨hn,hl⟩
    have hx : F x - G x = F (x-y) - G (x-y) := by rw [map_sub F x y,map_sub G x y,hy,sub_sub_sub_cancel_right]
    rw [hx,Submodule.coe_sub,map_sub]
    apply (filtration v t).sub_mem
    · exact (energy v).antitone (show t ≤ c - a by unfold c; linarith [le_max_left a b]) (hf _ _ hc)
    · exact (energy v).antitone (show t ≤ c - b by unfold c; linarith [le_max_right a b]) (hg _ _ hc)
  apply sub_eq_zero.mp
  apply Subtype.ext
  apply Subtype.ext
  funext j
  by_contra he
  let t := v j + (((F x - G x).val.val j).order : ℝ)
  have ht : t + 1 ≤ t := (mem_filtration_iff _ _ _).mp (close (t+1)) j he
  linarith

variable (k : Gauge w' v' U' V')
  (A : Operator w w' 0) (B : Operator v v' 0)
  (ha : ∀ i ∈ U, ∀ j, A.entry i j ≠ 0 → j ∈ U')
  (hb : ∀ i ∈ V, ∀ j, B.entry i j ≠ 0 → j ∈ V')

/-- Commutation of individual Laurent columns with the two frame changes. -/
def Compatible : Prop :=
  ∀ (i : U) (j : U'), g.factor i * B.entry (g.index i).val (k.index j).val =
    k.factor j * A.entry i.val j.val

def partMap : supported w U →ₗ[Coeff] supported w' U' :=
  A.linear.restrict (fun _ h => A.maps_supported ha h)

include ha hb in
theorem commute (h : g.Compatible k A B) (x : supported w U) :
    partMap B hb (g.act x) = k.act (partMap A ha x) := by
  let F := (partMap B hb).comp g.act
  let G := k.act.comp (partMap A ha)
  refine on_simplices (F := F) (G := G) (a := g.loss) (b := k.loss) ?_ ?_ ?_ x
  · intro y t hy
    change coordinates v' (B.linear (g.act y).val) ∈ _
    rw [Operator.coordinates_linear]
    simpa only [add_zero] using B.shift _ _ (g.shift y t hy)
  · intro y t hy
    apply k.shift
    change coordinates w' (A.linear y.val) ∈ _
    rw [Operator.coordinates_linear]
    simpa only [add_zero] using A.shift _ _ hy
  · intro i
    apply ext_on
    intro j
    obtain ⟨j,rfl⟩ := k.index.surjective j
    change (B.linear (g.act _).val).val _ = (k.act (partMap A ha _)).val.val _
    rw [g.act_simplex,Submodule.coe_smul,map_smul,Submodule.coe_smul,
      Pi.smul_apply,smul_eq_mul,k.act_at]
    change g.factor i * (B.linear (atom _ (g.index i).val)).val (k.index j).val =
      k.factor j * (A.linear (atom _ i.val)).val j.val
    rw [atom,atom,B.column,A.column]
    exact h i j

end Gauge

namespace Cells.Part

/-- Reindexing and changes of frame on the simplices of two pieces, with
matching incidences. No ambient identification beyond these pieces is needed. -/
structure Gauge {D E : Cells} (U : D.Part) (V : E.Part) where
  g₂ : Chains.Gauge D.w₂ E.w₂ U.S₂ V.S₂
  g₁ : Chains.Gauge D.w₁ E.w₁ U.S₁ V.S₁
  g₀ : Chains.Gauge D.w₀ E.w₀ U.S₀ V.S₀
  compat₂ : g₂.Compatible g₁ D.d₂ E.d₂
  compat₁ : g₁.Compatible g₀ D.d₁ E.d₁

namespace Gauge
variable {D E : Cells} {U : D.Part} {V : E.Part} (g : Gauge U V)

def map : MV.Map U.complex V.complex where
  f₂ := g.g₂.act
  f₁ := g.g₁.act
  f₀ := g.g₀.act
  comm₂ := g.g₂.commute g.g₁ D.d₂ E.d₂ U.face₂ V.face₂ g.compat₂
  comm₁ := g.g₁.commute g.g₀ D.d₁ E.d₁ U.face₁ V.face₁ g.compat₁

/-- Every homology class on the second piece comes from a cycle on the first,
and a class maps to zero only if its representative already bounded there. -/
theorem bijective : Function.Bijective g.map.induced := by
  have hi₀ : Function.Injective g.map.f₀ := g.g₀.equiv.injective
  have hi₁ : Function.Injective g.map.f₁ := g.g₁.equiv.injective
  have hs₁ : Function.Surjective g.map.f₁ := g.g₁.equiv.surjective
  have hs₂ : Function.Surjective g.map.f₂ := g.g₂.equiv.surjective
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    obtain ⟨x,hx,rfl⟩ := U.complex.represent u
    rw [MV.Map.induced_cls,MV.Chain.cls_zero] at hu
    obtain ⟨y,hy⟩ := hu
    obtain ⟨z,rfl⟩ := hs₂ y
    rw [g.map.comm₂] at hy
    exact (U.complex.cls_zero hx).mpr ⟨z, hi₁ hy⟩
  · intro u
    obtain ⟨x,hx,rfl⟩ := V.complex.represent u
    obtain ⟨y,rfl⟩ := hs₁ x
    have hy : U.complex.d₁ y = 0 := by
      apply hi₀
      rw [← g.map.comm₁,hx,map_zero]
    exact ⟨U.complex.cls y hy, g.map.induced_cls hy⟩

/-- A comparison between the completed first homologies, for example on a
common interior at a change of axis. -/
def equiv : U.H₁ ≃ₗ[Coeff] V.H₁ :=
  LinearEquiv.ofBijective g.map.induced g.bijective

end Gauge
end Cells.Part
end
end WildKnot.Chains
