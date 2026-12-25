module

public import WildKnot.SubcomplexTransport

@[expose] public section

/-!
# Local comparison with a bounded exterior readout

There is no finiteness assumption on the exterior. Truncation keeps the
columns meeting the cutoff and can change the readout. The controlled
filling estimate bounds this change in both complexes. Thus transporting a
finite truncation suffices to compare the projections.
-/

open TauCeti Filter Topology Module HahnSeries

namespace WildKnot
open Chains
noncomputable section

/-- A relative chain complex and its exterior readout in fixed boundary coordinates. -/
structure BoundedTest {m : ℕ} (P : Vec m →ₗ[Coeff] Vec m) (loss : ℝ) where
  D : FillingData
  z : Vec m → Expanded D.v
  cycle : ∀ v, D.nextMap (z v) = 0
  readout : Expanded D.w →+ Vec m
  recover : ∀ v p, D.boundary p = z v → readout p = P v
  read_bound : ∀ p a, p ∈ filtration D.w a → ∀ i, readout p i ≠ 0 →
    a - loss ≤ ((readout p i).order : ℝ)

namespace BoundedTest

variable {m : ℕ} {P : Vec m →ₗ[Coeff] Vec m} {loss : ℝ} (M : BoundedTest P loss)

/-- Keep finitely many whole columns. The discarded boundary is small. -/
theorem truncate (v : Vec m) (a : ℝ) :
    ∃ c, (Function.support (collect M.D.w c)).Finite ∧
      M.z v - M.D.boundary c ∈ filtration M.D.v a := by
  obtain ⟨_,hz⟩ := (energy M.D.v).exists_mem (M.z v)
  obtain ⟨p,hp,_⟩ := M.D.fill (M.cycle v) hz
  obtain ⟨c,hc,_,ha⟩ := cut M.D.w p ∅ Set.finite_empty a
  refine ⟨c,hc,?_⟩
  rw [← hp, ← map_sub]
  simpa only [add_zero] using (M.D.d.twist M.D.k).shift a (p-c) ha

theorem correct (v : Vec m) (c : Expanded M.D.w) {a : ℝ}
    (ha : M.z v - M.D.boundary c ∈ filtration M.D.v a) (i : Fin m)
    (hne : P v i - M.readout c i ≠ 0) :
    a - 3/8 - loss ≤ ((P v i - M.readout c i).order : ℝ) := by
  have hz : M.D.nextMap (M.z v - M.D.boundary c) = 0 := by
    rw [map_sub, M.cycle, M.D.square, sub_zero]
  obtain ⟨b,hb,hw⟩ := M.D.fill hz ha
  have h := M.recover v (b+c) (by rw [map_add,hb,sub_add_cancel])
  rw [map_add] at h
  have he : P v i - M.readout c i = M.readout b i := by
    rw [← h, Pi.add_apply, add_sub_cancel_right]
  rw [he] at hne ⊢
  exact M.read_bound b _ hw i hne

/-- Two readings with the same finite part differ by at most the larger
of the two correction bounds in the nonarchimedean norm. -/
theorem compare {Q : Vec m →ₗ[Coeff] Vec m} (N : BoundedTest Q loss)
    (v : Vec m) (c : Expanded M.D.w) (b : Expanded N.D.w)
    (he : N.readout b = M.readout c) {a : ℝ}
    (hc : M.z v - M.D.boundary c ∈ filtration M.D.v a)
    (hb : N.z v - N.D.boundary b ∈ filtration N.D.v a)
    (i : Fin m) (hn : Q v i - P v i ≠ 0) :
    a - 3/8 - loss ≤ ((Q v i - P v i).order : ℝ) := by
  let x := Q v i - N.readout b i
  let y := P v i - M.readout c i
  have e : Q v i - P v i = x + -y := by
    unfold x y
    rw [he]
    abel
  rw [e] at hn ⊢
  by_cases hx : x = 0
  · rw [hx,zero_add] at hn ⊢
    rw [order_neg]
    exact M.correct v c hc i (neg_ne_zero.mp hn)
  by_cases hy : y = 0
  · rw [hy,neg_zero,add_zero] at hn ⊢
    exact N.correct v b hb i hn
  apply le_trans _ (Int.cast_le (R := ℝ) |>.mpr (min_order_le_order_add hn))
  rw [Int.cast_min,order_neg]
  exact le_min (N.correct v b hb i hx) (M.correct v c hc i hy)

end BoundedTest

/-- The input from the two decompositions and the comparison on compact sets.
The target complex in 'transport' may depend on the chosen finite chain. -/
structure BoundedModel {T : Type*} [TopologicalSpace T] (n : T → ℕ) (x : T) where
  patch : Set T
  near : patch ∈ 𝓝 x
  connected : IsPreconnected patch
  dim : ℕ
  exterior : ℕ
  j : Vec dim →ₗ[Coeff] Vec exterior
  proj : patch → Vec dim →ₗ[Coeff] Vec dim
  exactness : ∀ y : patch, ∃ (m : ℕ) (i : Vec dim →ₗ[Coeff] Vec m)
      (q : Vec exterior × Vec m →ₗ[Coeff] Vec (n y.val)),
    Function.Surjective i ∧ Function.Exact (j.prod i) q ∧ Function.Surjective q ∧
      LinearMap.ker i = LinearMap.ker (proj y)
  loss : ℝ
  model : ∀ y, BoundedTest (proj y) loss
  transport : ∀ y v c, (Function.support (collect (model y).D.w c)).Finite →
    ∀ a, (model y).z v - (model y).D.boundary c ∈ filtration (model y).D.v a →
      ∀ᶠ u in 𝓝 y, ∃ (M : BoundedTest (proj u) loss) (b : Expanded M.D.w),
        M.readout b = (model y).readout c ∧ M.z v - M.D.boundary b ∈ filtration M.D.v a

def BoundedModel.chart {T : Type*} [TopologicalSpace T] {n : T → ℕ} {x : T}
    (L : BoundedModel n x) : BoundaryChart n x where
  patch := L.patch
  near := L.near
  connected := L.connected
  dim := L.dim
  exterior := L.exterior
  j := L.j
  proj := L.proj
  rank := by
    intro y
    obtain ⟨m,i,q,hi,he,hq,hk⟩ := L.exactness y
    obtain ⟨e⟩ := exterior_quotient L.j i q hi he hq
    rw [← hk, e.finrank_eq]
    simp [Vec]
  approx := by
    intro y v i N
    obtain ⟨c,hc,ha⟩ := (L.model y).truncate v (N + L.loss)
    filter_upwards [L.transport y v c hc _ ha] with u hu
    obtain ⟨M,b,hb,hw⟩ := hu
    rw [show (N : ℝ) - 3/8 = N + L.loss - 3/8 - L.loss by ring]
    exact (L.model y).compare M v c b hb ha hw i

namespace BoundedTest
variable {m : ℕ} {P Q : Vec m →ₗ[Coeff] Vec m} {a b : ℝ}

/-- Compare a finite set of columns and a possibly infinite set of rows.
The rows include the faces and the support of the chosen representative.
No finiteness of the representative in the completed complex is required. -/
structure Match (M : BoundedTest P a) (N : BoundedTest Q b) (v : Vec m)
    (S : Set M.D.upper) where
  hS : S.Finite
  T : Set M.D.middle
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

variable {M : BoundedTest P a} {N : BoundedTest Q b} {v : Vec m} {S : Set M.D.upper}
  (h : Match M N v S)

theorem commute (x : space M.D.w) (hx : Function.support x.val ⊆ S) (j : h.T) :
    ((N.D.d.twist N.D.k).linear (reindex M.D.w N.D.w h.hS h.col x)).val (h.row j) =
      ((M.D.d.twist M.D.k).linear x).val j.val := by
  let := h.hS.fintype
  rw [reindex_apply]
  conv_rhs => rw [decompose h.hS x hx]
  simp only [map_sum,map_smul,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,
    Pi.smul_apply,atom,Operator.column,h.edge]

theorem off (x : space M.D.w) (j : N.D.middle) (hj : j ∉ Set.range h.row) :
    ((N.D.d.twist N.D.k).linear (reindex M.D.w N.D.w h.hS h.col x)).val j = 0 := by
  let := h.hS.fintype
  rw [reindex_apply]
  simp only [map_sum,map_smul,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,
    Pi.smul_apply,atom,Operator.column]
  exact Finset.sum_eq_zero fun i _ => by rw [h.face' i j hj,smul_zero]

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
  · have hm := (weight_iff _ _).mp ha
    rw [FillingData.boundary,← Operator.coordinates_linear,weight_iff]
    intro j hj
    rw [map_sub,at_coord] at hj ⊢
    by_cases hmem : j ∈ Set.range h.row
    · obtain ⟨i,rfl⟩ := hmem
      have eq : atIndex N.D.v (h.row i) (N.z v) = atIndex M.D.v i.val (M.z v) := h.rep i
      rw [eq,h.commute x hc i] at hj ⊢
      rw [← h.weight i]
      specialize hm i.val
      rw [← hx,FillingData.boundary,← Operator.coordinates_linear,map_sub,at_coord] at hm
      exact hm hj
    · have hz : atIndex N.D.v j (N.z v) = 0 := h.supp' j hmem
      exact (hj (by rw [hz,h.off x j hmem,sub_zero])).elim

end Match
end BoundedTest
end
end WildKnot
