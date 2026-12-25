module

public import WildKnot.Deck

@[expose] public section

/-!
# Constructing a controlled contraction from the cut lemma

At one degree the geometric input is a finite rational filling after lowering
the cut by two mesh units and allowing one more unit for the simplex width.
The construction uses one further mesh unit for the strict cut.
No contraction, equivariant choice of fillings, or completed-chain filling is
assumed by the main theorem.
-/

namespace WildKnot.Deck
open Chains
noncomputable section

variable {ι κ J L : Type} {r : ℕ} {w : ι → ℝ} {v : κ → ℝ} {u : J → ℝ} {z : L → ℝ}

/-- The finite rational conclusion of the cut and simplicial comparison lemmas.
One mesh unit rη is 1/32. -/
def Cut (d : Matrix r w v 0) (b : Matrix r v u 0) : Prop :=
  ∀ (a : ℝ) (x : Chain κ), b.act x = 0 → (∀ p ∈ x.support, a < ht r v p) →
    ∃ y, d.act y = x ∧ High r w (a - 3/32) y

def Contracts {a b : ℝ} (d : Matrix r w v 0) (g : Matrix r v u 0)
    (H : Matrix r v w a) (K : Matrix r u v b) : Prop :=
  ∀ x, d.act (H.act x) + K.act (g.act x) = x

theorem contracts_of_basis {a b : ℝ} (d : Matrix r w v 0) (g : Matrix r v u 0)
    (H : Matrix r v w a) (K : Matrix r u v b)
    (he : ∀ i, d.act (H.col i) = e i 0 - K.act (g.col i)) :
    Contracts d g H K := by
  have eq : d.act.comp H.act + K.act.comp g.act = LinearMap.id := by
    apply linear_ext
    intro i n
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Matrix.act_e,
      Matrix.equivariant, he, map_sub, sub_add_cancel, translate_e, add_zero,
      LinearMap.id_apply]
  exact fun x => DFunLike.congr_fun eq x

/-- Pick a filling independently on each orbit. Extend equivariantly and linearly. -/
theorem step {loss : ℝ} (hl : 0 ≤ loss)
    {d : Matrix r w v 0} {g : Matrix r v u 0} (hc : Cut d g)
    (K : Matrix r u v (-loss))
    (hz : ∀ x, g.act (x - K.act (g.act x)) = 0) :
    ∃ H : Matrix r v w (-(loss + 1/8)), Contracts d g H K := by
  have exists_col (i : κ) : ∃ y, d.act y = e i 0 - K.act (g.col i) ∧
      High r w (v i + -(loss + 1/8)) y := by
    have h : High r u (v i) (g.col i) := by simpa using g.bound i
    have h₀ : High r v (v i + -loss) (e i 0) := (high_base i).weaken (by linarith)
    have hb := h₀.sub (K.shift h)
    have hy := hz (e i 0)
    rw [Matrix.act_base] at hy
    obtain ⟨y,he,hw⟩ := hc (v i - loss - 1/32) _ hy
      (fun p hp => lt_of_lt_of_le (by linarith) (hb p hp))
    exact ⟨y,he,hw.weaken (by linarith)⟩
  choose col eq bound using exists_col
  exact ⟨⟨col,bound⟩,contracts_of_basis _ _ _ _ eq⟩

theorem step_next {loss a : ℝ} (hl : 0 ≤ loss)
    {d : Matrix r w v 0} {g : Matrix r v u 0} {f : Matrix r u z 0}
    {K : Matrix r u v (-loss)} {M : Matrix r z u a}
    (hc : Cut d g) (hsq : ∀ x, f.act (g.act x) = 0) (prev : Contracts g f K M) :
    ∃ H : Matrix r v w (-(loss + 1/8)), Contracts d g H K := by
  apply step hl hc
  intro x
  have h := prev (g.act x)
  rw [hsq,map_zero,add_zero] at h
  rw [map_sub,h,sub_self]

def emptyWeight (_ : Empty) : ℝ := 0

def zero (r : ℕ) (w : ι → ℝ) (v : κ → ℝ) (a : ℝ) : Matrix r w v a where
  col _ := 0
  bound _ := high_zero

@[simp] theorem zero_act (x : Chain ι) (a : ℝ) :
    (zero r w v a).act x = 0 := by
  have h : (zero r w v a).act = 0 := by
    apply linear_ext
    intro i n
    rw [Matrix.act_e]
    change translate n (0 : Chain κ) = 0
    exact map_zero _
  rw [h,LinearMap.zero_apply]

/-- In degree zero there is no preceding homotopy. -/
theorem step_zero {d : Matrix r w v 0} (hc : Cut d (zero r v emptyWeight 0)) :
    ∃ H : Matrix r v w (-(1/8)), ∀ x, d.act (H.act x) = x := by
  obtain ⟨H,h⟩ := step (loss := 0) le_rfl hc (zero r emptyWeight v (-0))
    (fun _ => zero_act _ _)
  refine ⟨H.relax (by norm_num), fun x => ?_⟩
  have he := h x
  rw [zero_act, add_zero] at he
  exact he

theorem degree_one {d : Matrix r w v 0} {g : Matrix r v u 0}
    (hg : Cut g (zero r u emptyWeight 0)) (hd : Cut d g) :
    ∃ (H : Matrix r v w (-(2/8))) (K : Matrix r u v (-(1/8))),
      Contracts d g H K := by
  obtain ⟨K,hK⟩ := step_zero hg
  obtain ⟨H,hH⟩ := step (by norm_num : (0:ℝ) ≤ 1/8) hd K
    (fun x => by rw [map_sub,hK,sub_self])
  exact ⟨H.relax (by norm_num),K,hH⟩

theorem degree_two {d : Matrix r w v 0} {g : Matrix r v u 0} {f : Matrix r u z 0}
    (hf : Cut f (zero r z emptyWeight 0)) (hg : Cut g f) (hd : Cut d g)
    (hsq : ∀ x, f.act (g.act x) = 0) :
    ∃ (H : Matrix r v w (-(3/8))) (K : Matrix r u v (-(2/8))),
      Contracts d g H K := by
  obtain ⟨K,M,hK⟩ := degree_one hf hg
  obtain ⟨H,hH⟩ := step_next (by norm_num : (0:ℝ) ≤ 2/8) hd hsq hK
  exact ⟨H.relax (by norm_num),K,hH⟩

/-- A chain equation for the twisted boundaries is needed only on the original
simplices, with coefficient one. -/
def Square (d : Matrix r w v 0) (g : Matrix r v u 0)
    (k : ι → κ → ℤ) (l : κ → J → ℤ) : Prop :=
  ∀ i, (g.down.twist l).linear ((d.down.twist k).linear (unit w i)) = 0

theorem Square.on_gen {d : Matrix r w v 0} {g : Matrix r v u 0}
    {k : ι → κ → ℤ} {l : κ → J → ℤ} (sq : Square d g k l)
    (p : ι × ℤ) : (g.down.twist l).act ((d.down.twist k).act (gen w p)) = 0 := by
  obtain ⟨i,n⟩ := p
  rw [gen_base (r := r) w i n,project_base,Operator.commutes,Operator.commutes,
    ← Operator.coordinates_linear, ← Operator.coordinates_linear,sq i,map_zero,map_zero]

def data {a b : ℝ} {d : Matrix r w v 0} {g : Matrix r v u 0}
    {H : Matrix r v w a} {K : Matrix r u v b}
    (con : Contracts d g H K) (ha : -(3/8) ≤ a) (hb : -(3/8) ≤ b)
    {k : ι → κ → ℤ} {l : κ → J → ℤ} (sq : Square d g k l) : FillingData where
  upper := ι
  middle := κ
  lower := J
  w := w
  v := v
  u := u
  d := d.down
  b := g.down
  H := (H.relax ha).down
  K := (K.relax hb).down
  k := k
  l := l
  sq := sq.on_gen
  contract := descend_identity d g (H.relax ha) (K.relax hb) con

/-- Direct implication from the finite cut condition to twisted, completed filling.
The final chain can have infinite support. -/
theorem twisted_fill {a b : ℝ} {d : Matrix r w v 0} {g : Matrix r v u 0}
    {H : Matrix r v w a} {K : Matrix r u v b}
    (con : Contracts d g H K) (ha : -(3/8) ≤ a) (hb : -(3/8) ≤ b)
    {k : ι → κ → ℤ} {l : κ → J → ℤ} (sq : Square d g k l)
    (x : space v) (c : ℝ) (hx : (g.down.twist l).linear x = 0)
    (hw : ∀ i, x.val i ≠ 0 → c ≤ v i + ((x.val i).order : ℝ)) :
    ∃ p : space w, (d.down.twist k).linear p = x ∧
      ∀ i, p.val i ≠ 0 → c - 3/8 ≤ w i + ((p.val i).order : ℝ) :=
  (data con ha hb sq).laurent x c hx hw

end
end WildKnot.Deck
