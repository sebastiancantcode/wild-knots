module

public import WildKnot.SubcomplexFilling

@[expose] public section

/-!
# Transfer of a finite comparison

Only a finite list of columns, the rows meeting them and the chosen boundary
cycle are compared. The labels on the two sides need not coincide. Linear
maps on completed chains and additive readouts are reduced to checks on
the indicated simplices.
-/

open HahnSeries

namespace WildKnot
noncomputable section

namespace Chains
variable {ι κ : Type} {w : ι → ℝ} {w' : κ → ℝ}

/-- The unit Laurent coefficient on one simplex. -/
def atom (w : ι → ℝ) (i : ι) : space w := (coordinates w).symm (gen w (i,0))

theorem atom_val [DecidableEq ι] (i j : ι) :
    (atom w i).val j = if j = i then 1 else 0 := by
  change atIndex w j (gen w (i,0)) = _
  rw [at_gen,single_zero_one]

theorem decompose {S : Set ι} (hS : S.Finite) (x : space w)
    (hx : Function.support x.val ⊆ S) :
    letI := hS.fintype
    x = ∑ i : S, x.val i.val • atom w i.val := by
  classical
  let := hS.fintype
  apply Subtype.ext
  funext i
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, atom_val]
  by_cases hi : i ∈ S
  · rw [Finset.sum_eq_single (⟨i,hi⟩ : S)]
    · simp
    · intro k _ h
      have hk : i ≠ k.val := fun e => h (Subtype.ext e.symm)
      simp [hk]
    · simp
  · have hx' : x.val i = 0 := by_contra fun e => hi (hx e)
    rw [hx']
    exact (Finset.sum_eq_zero fun k _ => by
      have hk : i ≠ k.val := fun e => hi (e.symm ▸ k.property)
      simp [hk]).symm

/-- Transfer by a finite injection of simplex labels. -/
def reindex (w : ι → ℝ) (w' : κ → ℝ) {S : Set ι} (hS : S.Finite) (e : S ↪ κ) :
    space w →ₗ[Coeff] space w' :=
  letI := hS.fintype
  ∑ i : S, ((LinearMap.proj i.val : (ι → Coeff) →ₗ[Coeff] Coeff).comp
    (space w).subtype).smulRight (atom w' (e i))

variable {S : Set ι} (hS : S.Finite) (e : S ↪ κ)

theorem reindex_apply (x : space w) :
    letI := hS.fintype
    reindex w w' hS e x = ∑ i : S, x.val i.val • atom w' (e i) := by
  simp [reindex, LinearMap.sum_apply]

theorem reindex_on (x : space w) (i : S) :
    (reindex w w' hS e x).val (e i) = x.val i.val := by
  classical
  let := hS.fintype
  rw [reindex_apply]
  simp [Finset.sum_apply,atom_val,e.injective.eq_iff]

theorem reindex_off (x : space w) (j : κ) (hj : j ∉ Set.range e) :
    (reindex w w' hS e x).val j = 0 := by
  classical
  let := hS.fintype
  rw [reindex_apply]
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, atom_val]
  exact Finset.sum_eq_zero fun i _ => by
    have he : j ≠ e i := fun h => hj ⟨i,h.symm⟩
    simp [he]

theorem reindex_of_match (x : space w) (y : space w')
    (ho : ∀ i : S, y.val (e i) = x.val i.val)
    (hz : ∀ j ∉ Set.range e, y.val j = 0) : y = reindex w w' hS e x := by
  apply Subtype.ext
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    exact (ho i).trans (reindex_on hS e x i).symm
  · exact (hz j h).trans (reindex_off hS e x j h).symm

theorem reindex_weight (hw : ∀ i : S, w i.val = w' (e i))
    (x : space w) (a : ℝ) (ha : coordinates w x ∈ filtration w a) :
    coordinates w' (reindex w w' hS e x) ∈ filtration w' a := by
  rw [mem_filtration_iff] at ha ⊢
  intro j hj
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    rw [reindex_on] at hj ⊢
    rw [← hw]
    exact ha _ hj
  · exact (hj (reindex_off hS e x j h)).elim

end Chains

open Chains

namespace TestComplex
variable {m : ℕ} {P Q : Vec m →ₗ[Coeff] Vec m} {a b : ℝ}

/-- Finite common data for comparing a boundary vector v.
The two simplicial complexes may be unrelated outside the indicated columns,
their incident rows and the support of the chosen representative. -/
structure Match (M : TestComplex P a) (N : TestComplex Q b) (v : Vec m)
    (S : Set M.D.upper) where
  hS : S.Finite
  T : Set M.D.middle
  hT : T.Finite
  col : S ↪ N.D.upper
  row : T ↪ N.D.middle
  weight : ∀ j : T, M.D.v j.val = N.D.v (row j)
  edge : ∀ i : S, ∀ j : T, (N.D.d.twist N.D.k).entry (col i) (row j) =
    (M.D.d.twist M.D.k).entry i.val j.val
  face : ∀ i : S, ∀ j ∉ T, (M.D.d.twist M.D.k).entry i.val j = 0
  face' : ∀ i : S, ∀ j ∉ Set.range row, (N.D.d.twist N.D.k).entry (col i) j = 0
  rep : ∀ j : T, collect N.D.v (N.z v) (row j) = collect M.D.v (M.z v) j.val
  supp : ∀ j ∉ T, collect M.D.v (M.z v) j = 0
  supp' : ∀ j ∉ Set.range row, collect N.D.v (N.z v) j = 0
  read : ∀ i : S, ∀ c : Coeff,
    N.readout (coordinates N.D.w (c • atom N.D.w (col i))) =
    M.readout (coordinates M.D.w (c • atom M.D.w i.val))

namespace Match

variable {M : TestComplex P a} {N : TestComplex Q b} {v : Vec m} {S : Set M.D.upper}
  (h : Match M N v S)

theorem column (i : S) :
    (N.D.d.twist N.D.k).linear (atom N.D.w (h.col i)) =
    reindex M.D.v N.D.v h.hT h.row ((M.D.d.twist M.D.k).linear (atom M.D.w i.val)) := by
  apply reindex_of_match
  · intro j
    rw [atom,atom,Operator.column,Operator.column]
    exact h.edge i j
  · intro j hj
    rw [atom,Operator.column]
    exact h.face' i j hj

theorem commute (x : space M.D.w) (hx : Function.support x.val ⊆ S) :
    (N.D.d.twist N.D.k).linear (reindex M.D.w N.D.w h.hS h.col x) =
      reindex M.D.v N.D.v h.hT h.row ((M.D.d.twist M.D.k).linear x) := by
  let := h.hS.fintype
  rw [reindex_apply]
  conv_rhs => rw [decompose h.hS x hx]
  simp only [map_sum,map_smul,h.column]

theorem readout (x : space M.D.w) (hx : Function.support x.val ⊆ S) :
    N.readout (coordinates N.D.w (reindex M.D.w N.D.w h.hS h.col x)) =
      M.readout (coordinates M.D.w x) := by
  let := h.hS.fintype
  rw [reindex_apply]
  conv_rhs => rw [decompose h.hS x hx]
  simp only [map_sum,h.read]

include h in
theorem transfer (c : Expanded M.D.w) (hc : Function.support (collect M.D.w c) ⊆ S)
    (a : ℝ) (ha : M.z v - M.D.boundary c ∈ filtration M.D.v a) :
    ∃ b : Expanded N.D.w, N.readout b = M.readout c ∧
      N.z v - N.D.boundary b ∈ filtration N.D.v a := by
  let x := (coordinates M.D.w).symm c
  have hx : coordinates M.D.w x = c := (coordinates M.D.w).apply_symm_apply c
  refine ⟨coordinates N.D.w (reindex M.D.w N.D.w h.hS h.col x),?_,?_⟩
  · rw [h.readout x hc,hx]
  · let y := (coordinates M.D.v).symm (M.z v)
    have he : (coordinates N.D.v).symm (N.z v) =
        reindex M.D.v N.D.v h.hT h.row y :=
      reindex_of_match _ _ _ _ h.rep h.supp'
    have hz : N.z v = coordinates N.D.v (reindex M.D.v N.D.v h.hT h.row y) :=
      ((coordinates N.D.v).apply_symm_apply _).symm.trans (congrArg (coordinates N.D.v) he)
    rw [hz, FillingData.boundary, ← Operator.coordinates_linear, h.commute x hc,
      ← map_sub, ← map_sub]
    apply reindex_weight h.hT h.row h.weight
    rw [map_sub, Operator.coordinates_linear,hx,
      show coordinates M.D.v y = M.z v from (coordinates M.D.v).apply_symm_apply _]
    exact ha

end Match
end TestComplex
end
end WildKnot
