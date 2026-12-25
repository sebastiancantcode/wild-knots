module

public import WildKnot.GraphDeck

@[expose] public section

/-!
# A power of the deck difference from the same cut in every degree

Write A for 1 − T. Suppose every finite cycle above a cut bounds there
after applying A and lowering the cut by a controlled amount. In degree n
the inductive construction closes a simplex using the previous homotopy,
then fills the A-multiple of that cycle. Every step raises by one the power
of A to which the homotopy applies. The three identities obtained in this
way have the same right hand side A³ after padding the lower operators
with the remaining powers of A. Positive translations cost no height.
-/

namespace WildKnot.Deck
noncomputable section

variable {ι κ J L : Type} {r : ℕ} {w : ι → ℝ} {v : κ → ℝ} {u : J → ℝ} {z : L → ℝ}

/-- Identity minus the positive deck transformation. -/
def difference (x : Chain ι) : Chain ι := x - translate 1 x

theorem difference_sub (x y : Chain ι) :
    difference (x - y) = difference x - difference y := by
  unfold difference
  rw [map_sub]
  abel

theorem translate_difference (k : ℤ) (x : Chain ι) :
    translate k (difference x) = difference (translate k x) := by
  simp only [difference,map_sub,← translate_add,add_comm k (1 : ℤ)]

theorem translate_differences (n : ℕ) (k : ℤ) (x : Chain ι) :
    translate k (difference^[n] x) = difference^[n] (translate k x) :=
  Function.Commute.iterate_right (translate_difference k) n x

theorem Matrix.act_differences {a : ℝ} (d : Matrix r w v a) (n : ℕ) (x : Chain ι) :
    d.act (Deck.difference^[n] x) = Deck.difference^[n] (d.act x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    simp only [Deck.difference,map_sub,d.equivariant,ih]

theorem High.differences {a : ℝ} {x : Chain ι} (hx : High r w a x) (n : ℕ) :
    High r w a (Deck.difference^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.difference

def GraphPowerContracts (n : ℕ) {a b : ℝ} (d : Matrix r w v 0) (g : Matrix r v u 0)
    (H : Matrix r v w a) (K : Matrix r u v b) : Prop :=
  ∀ x, d.act (H.act x) + K.act (g.act x) = difference^[n] x

theorem power_contracts_of_basis (n : ℕ) {a b : ℝ} (d : Matrix r w v 0)
    (g : Matrix r v u 0) (H : Matrix r v w a) (K : Matrix r u v b)
    (he : ∀ i, d.act (H.col i) = difference^[n] (e i 0) - K.act (g.col i)) :
    GraphPowerContracts n d g H K := by
  let A : Module.End ℚ (Chain κ) := LinearMap.id - translate 1
  have hA (x : Chain κ) : (A ^ n) x = difference^[n] x := by
    rw [pow_apply_eq_iterate]
    rfl
  have eq : d.act.comp H.act + K.act.comp g.act = A ^ n := by
    apply linear_ext
    intro i k
    rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,hA,
      H.act_e,g.act_e,d.equivariant,K.equivariant,← map_add,he,sub_add_cancel,
      translate_differences,translate_e,add_zero]
  exact fun x => (DFunLike.congr_fun eq x).trans (hA x)

/-- Apply an extra translation difference to both operators. -/
theorem GraphPowerContracts.raise {n : ℕ} {a b : ℝ} {d : Matrix r w v 0}
    {g : Matrix r v u 0} {H : Matrix r v w a} {K : Matrix r u v b}
    (h : GraphPowerContracts n d g H K) :
    GraphPowerContracts (n+1) d g H.difference K.difference := by
  intro x
  rw [Function.iterate_succ_apply',← h, H.difference_act,K.difference_act,
    map_sub,d.equivariant,difference,map_add]
  abel

/-- Correct a generator by a lower homotopy and fill its deck difference. -/
theorem power_step (n : ℕ) {loss : ℝ} (hl : 0 ≤ loss)
    {d : Matrix r w v 0} {g : Matrix r v u 0} (hc : GraphCut d g)
    (K : Matrix r u v (-loss))
    (hz : ∀ x, g.act (difference^[n] x - K.act (g.act x)) = 0) :
    ∃ H : Matrix r v w (-(loss + 1/8)), GraphPowerContracts (n+1) d g H K.difference := by
  have exists_col (i : κ) : ∃ y, d.act y = difference^[n+1] (e i 0) -
      K.difference.act (g.col i) ∧ High r w (v i + -(loss + 1/8)) y := by
    have h : High r u (v i) (g.col i) := by simpa using g.bound i
    have h₀ : High r v (v i + -loss) (e i 0) := (high_base i).weaken (by linarith)
    have hb := (h₀.differences n).sub (K.shift h)
    have hy := hz (e i 0)
    rw [Matrix.act_base] at hy
    obtain ⟨y,he,hw⟩ := hc (v i - loss - 1/32) _ hy
      (fun p hp => lt_of_lt_of_le (by linarith) (hb p hp))
    refine ⟨y,?_,hw.weaken (by linarith)⟩
    rw [he,K.difference_act,Function.iterate_succ_apply']
    exact difference_sub _ _
  choose col eq bound using exists_col
  exact ⟨⟨col,bound⟩,power_contracts_of_basis _ _ _ _ _ eq⟩

/-- The lower-degree identity makes the correction a cycle. -/
theorem power_step_next {n : ℕ} {loss a : ℝ} (hl : 0 ≤ loss)
    {d : Matrix r w v 0} {g : Matrix r v u 0} {f : Matrix r u z 0}
    {K : Matrix r u v (-loss)} {M : Matrix r z u a}
    (hc : GraphCut d g) (hsq : ∀ x, f.act (g.act x) = 0)
    (prev : GraphPowerContracts n g f K M) :
    ∃ H : Matrix r v w (-(loss + 1/8)), GraphPowerContracts (n+1) d g H K.difference := by
  apply power_step n hl hc
  intro x
  have h := prev (g.act x)
  rw [hsq,map_zero,add_zero] at h
  rw [map_sub,g.act_differences,h,sub_self]

/-- A filling of a cycle gives a filling of its deck difference at the same height. -/
theorem Cut.graph {d : Matrix r w v 0} {g : Matrix r v u 0} (h : Cut d g) :
    GraphCut d g := by
  intro a x hx ht
  obtain ⟨y,he,hy⟩ := h a x hx ht
  exact ⟨y - translate 1 y,by rw [map_sub,d.equivariant,he],hy.difference⟩

namespace Skeleton
variable (D : Skeleton r)

/-- The sole geometric condition in all three degrees is controlled
bounding of the positive translation difference. -/
structure PowerCuts : Prop where
  c₀ : GraphCut D.d₁ (zero r D.w₀ emptyWeight 0)
  c₁ : GraphCut D.d₂ D.d₁
  c₂ : GraphCut D.d₃ D.d₂

theorem GraphCuts.power {D : Skeleton r} (C : D.GraphCuts) : D.PowerCuts :=
  ⟨C.c₀.graph,C.c₁,C.c₂.graph⟩

theorem Cuts.power {D : Skeleton r} (C : D.Cuts) : D.PowerCuts :=
  ⟨C.c₀.graph,C.c₁.graph,C.c₂.graph⟩

namespace PowerCuts
variable {D} (C : D.PowerCuts)
include C

/-- The same three homotopy operators work simultaneously in degrees
zero through two. -/
theorem homotopy :
    ∃ (H : Matrix r D.w₂ D.w₃ (-(3/8))) (K : Matrix r D.w₁ D.w₂ (-(2/8)))
      (M : Matrix r D.w₀ D.w₁ (-(1/8))),
      GraphPowerContracts 3 D.d₃ D.d₂ H K ∧ GraphPowerContracts 3 D.d₂ D.d₁ K M ∧
      ∀ x, D.d₁.act (M.act x) = difference^[3] x := by
  obtain ⟨M,hM⟩ := power_step 0 (loss := 0) le_rfl C.c₀ (zero r emptyWeight D.w₀ (-0))
    (fun _ => zero_act _ _)
  obtain ⟨K,hK⟩ := power_step_next (by norm_num : (0:ℝ) ≤ 0+1/8) C.c₁
    (fun _ => zero_act _ _) hM
  obtain ⟨H,hH⟩ := power_step_next (by norm_num : (0:ℝ) ≤ 0+1/8+1/8) C.c₂
    (square_upstairs _ _ D.chain₂) hK
  refine ⟨H.relax (by norm_num),K.difference.relax (by norm_num),
    M.difference.difference.relax (by norm_num),hH,hK.raise,?_⟩
  intro x
  have he := hM.raise.raise x
  rw [zero_act,map_zero,add_zero] at he
  exact he

theorem partial_contraction :
    ∃ (H : Matrix r D.w₁ D.w₂ (-(2/8))) (K : Matrix r D.w₀ D.w₁ (-(1/8))),
      GraphPowerContracts 3 D.d₂ D.d₁ H K := by
  obtain ⟨_,H,K,_,h,_⟩ := C.homotopy
  exact ⟨H,K,h⟩

theorem top_contraction :
    ∃ (H : Matrix r D.w₂ D.w₃ (-(3/8))) (K : Matrix r D.w₁ D.w₂ (-(2/8))),
      GraphPowerContracts 3 D.d₃ D.d₂ H K := by
  obtain ⟨H,K,_,h,_⟩ := C.homotopy
  exact ⟨H,K,h⟩

end PowerCuts
end Skeleton
end
end WildKnot.Deck
