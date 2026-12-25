module

public import WildKnot.Linearity

@[expose] public section

/-!
# Finite chains on a free cyclic cover

A generator (i,n) means the n-th translate of the chosen lift of i. Heights
are measured in weight units, so the period of the height is r. The map
'project' specializes the positive deck transformation to s(r).
-/

namespace WildKnot.Deck

open Chains HahnSeries
noncomputable section

abbrev Chain (ι : Type) := (ι × ℤ) →₀ ℚ
variable {ι κ J : Type} {r : ℕ} {w : ι → ℝ} {v : κ → ℝ} {u : J → ℝ}

def e (i : ι) (n : ℤ) : Chain ι := Finsupp.single (i,n) 1

def translate (k : ℤ) : Chain ι →ₗ[ℚ] Chain ι :=
  Finsupp.linearCombination ℚ (fun p => e p.1 (k + p.2))

@[simp] theorem translate_e (i : ι) (n k : ℤ) :
    translate k (e i n) = e i (k+n) := by
  simp [e, translate]

theorem linear_ext {M : Type*} [AddCommGroup M] [Module ℚ M]
    {A B : Chain ι →ₗ[ℚ] M} (h : ∀ i n, A (e i n) = B (e i n)) : A = B := by
  apply Finsupp.lhom_ext
  rintro ⟨i,n⟩ c
  rw [← Finsupp.smul_single_one, map_smul, map_smul]
  exact congrArg (c • ·) (h i n)

@[simp] theorem translate_zero (x : Chain ι) : translate 0 x = x := by
  have h : (translate 0 : Chain ι →ₗ[ℚ] Chain ι) = LinearMap.id :=
    linear_ext fun _ _ => by simp
  rw [h]
  rfl

theorem translate_add (k n : ℤ) (x : Chain ι) :
    translate (k+n) x = translate k (translate n x) := by
  have h : (translate (k+n) : Chain ι →ₗ[ℚ] Chain ι) =
      (translate k).comp (translate n) := linear_ext fun _ _ => by simp [add_assoc]
  exact DFunLike.congr_fun h x

def ht (r : ℕ) (w : ι → ℝ) (p : ι × ℤ) : ℝ := w p.1 + (r : ℝ) * p.2

def High (r : ℕ) (w : ι → ℝ) (a : ℝ) (x : Chain ι) : Prop :=
  ∀ p ∈ x.support, a ≤ ht r w p

variable {a b : ℝ} {x y : Chain ι}

theorem High.weaken (h : High r w a x) (hle : b ≤ a) : High r w b x :=
  fun p hp => hle.trans (h p hp)

theorem High.add (hx : High r w a x) (hy : High r w a y) : High r w a (x+y) := by
  classical
  exact fun p hp => (Finset.mem_union.mp (Finsupp.support_add hp)).elim (hx p) (hy p)

theorem High.sub (hx : High r w a x) (hy : High r w a y) : High r w a (x-y) := by
  classical
  exact fun p hp => (Finset.mem_union.mp (Finsupp.support_sub hp)).elim (hx p) (hy p)

theorem High.smul (hx : High r w a x) (c : ℚ) : High r w a (c • x) :=
  fun p hp => hx p (Finsupp.support_smul hp)

theorem high_zero : High r w a 0 := by simp [High]

theorem high_e (i : ι) (n : ℤ) : High r w (ht r w (i,n)) (e i n) := by
  intro p hp
  have : p = (i,n) := Finset.mem_singleton.mp (Finsupp.support_single_subset hp)
  subst p
  exact le_rfl

theorem high_base (i : ι) : High r w (w i) (e i 0) := by
  simpa [ht] using high_e (r := r) (w := w) i 0

theorem High.map {F : Chain ι →ₗ[ℚ] Chain κ} (hx : High r w a x)
    (hb : ∀ i n, High r v (ht r w (i,n) + b) (F (e i n))) :
    High r v (a+b) (F x) := by
  have eq : F x = ∑ p ∈ x.support, (x p) • F (e p.1 p.2) := by
    conv_lhs => rw [← x.sum_single]
    simp [Finsupp.sum,e,← map_smul]
  rw [eq]
  apply Finset.sum_induction _ (High r v (a+b)) (fun _ _ => High.add) high_zero
  exact fun p hp => ((hb p.1 p.2).weaken (add_le_add_left (hx p hp) _)).smul _

theorem High.translate (hx : High r w a x) (k : ℤ) :
    High r w (a + (r : ℝ) * k) (Deck.translate k x) := by
  apply hx.map
  intro i n
  rw [translate_e]
  apply (high_e _ _).weaken
  simp only [ht,Int.cast_add]
  linarith

/-- A finite column at a chosen lift determines a unique equivariant matrix. -/
structure Matrix (r : ℕ) (w : ι → ℝ) (v : κ → ℝ) (gain : ℝ) where
  col : ι → Chain κ
  bound : ∀ i, High r v (w i + gain) (col i)

namespace Matrix
variable (A : Matrix r w v a)

def act : Chain ι →ₗ[ℚ] Chain κ :=
  Finsupp.linearCombination ℚ (fun p => translate p.2 (A.col p.1))

@[simp] theorem act_e (i : ι) (n : ℤ) : A.act (e i n) = translate n (A.col i) := by
  simp [act,e]

@[simp] theorem act_base (i : ι) : A.act (e i 0) = A.col i := by simp

theorem equivariant (n : ℤ) (x : Chain ι) :
    A.act (translate n x) = translate n (A.act x) := by
  have h : A.act.comp (translate n) = (translate n).comp A.act :=
    linear_ext fun _ _ => by simp [translate_add]
  exact DFunLike.congr_fun h x

theorem shift (hx : High r w b x) : High r v (b+a) (A.act x) := by
  apply hx.map
  intro i n
  rw [act_e]
  apply ((A.bound i).translate n).weaken
  simp only [ht]
  linarith

def relax (h : b ≤ a) : Matrix r w v b where
  col := A.col
  bound i := (A.bound i).weaken (by linarith)

end Matrix

def unit (w : ι → ℝ) (i : ι) : space w := (coordinates w).symm (gen w (i,0))

theorem unit_val [DecidableEq ι] (i j : ι) : (unit w i).val j = if j = i then 1 else 0 := by
  change atIndex w j (gen w (i,0)) = _
  rw [at_gen,single_zero_one]

def project (r : ℕ) (w : ι → ℝ) : Chain ι →ₗ[ℚ] space w :=
  Finsupp.linearCombination ℚ fun p => s r ^ p.2 • unit w p.1

@[simp] theorem project_e (i : ι) (n : ℤ) :
    project r w (e i n) = s r ^ n • unit w i := by simp [e,project]

@[simp] theorem project_base (i : ι) : project r w (e i 0) = unit w i := by simp

theorem project_translate (n : ℤ) (x : Chain ι) :
    project r w (translate n x) = s r ^ n • project r w x := by
  have h : (project r w).comp (translate n) = s r ^ n • project r w := by
    apply linear_ext
    intro i k
    simp [zpow_add₀ (s_ne r), smul_smul]
  exact DFunLike.congr_fun h x

theorem zorder {c : Coeff} (hc : c ≠ 0) (n : ℤ) : (c ^ n).order = n * c.order := by
  have h : c⁻¹.order = -c.order := by
    have := HahnSeries.order_mul hc (inv_ne_zero hc)
    rw [mul_inv_cancel₀ hc, order_one] at this
    omega
  obtain ⟨m,rfl|rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, order_pow, nsmul_eq_mul]
  · rw [zpow_neg,zpow_natCast,← inv_pow,order_pow,nsmul_eq_mul,h]
    ring

theorem projected_high (hx : High r w a x) :
    coordinates w (project r w x) ∈ filtration w a := by
  classical
  rw [project,Finsupp.linearCombination_apply,Finsupp.sum,map_sum]
  apply AddSubgroup.sum_mem
  intro p hp
  rw [mem_filtration_iff]
  intro i hn
  rw [← Rat.cast_smul_eq_qsmul Coeff, smul_smul, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul,unit_val] at hn ⊢
  split at hn
  next h =>
    rw [ite_eq_left h,mul_one] at *
    obtain ⟨hc,he⟩ := mul_ne_zero_iff.mp hn
    have hq : ((x p : ℚ) : Coeff).order = 0 := by
      rw [show ((x p : ℚ) : Coeff) = HahnSeries.C (x p) by simp, order_C]
    rw [order_mul hc he, hq, zero_add, zorder (s_ne r), s_order]
    subst i
    have ht := hx p hp
    unfold Deck.ht at ht
    push_cast
    simpa [mul_comm] using ht
  next => simp_all

theorem projected_finite (r : ℕ) (w : ι → ℝ) (x : Chain ι) :
    (Function.support (project r w x).val).Finite := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, Submodule.coe_add]
    exact (hx.union hy).subset (Function.support_add _ _)
  | single p q =>
    obtain ⟨i,n⟩ := p
    rw [← Finsupp.smul_single_one]
    change (Function.support (project r w (q • e i n)).val).Finite
    rw [map_smul, project_e, ← Rat.cast_smul_eq_qsmul Coeff, smul_smul]
    apply (Set.finite_singleton i).subset
    intro j hj
    by_contra he
    have h : j ≠ i := he
    exact hj (by simp [unit_val,h])

namespace Matrix
variable (A : Matrix r w v a)

/-- Descend a controlled, equivariant rational matrix to a Laurent matrix. -/
def down : Operator w v a where
  entry i := (project r v (A.col i)).val
  finite i := projected_finite r v (A.col i)
  bound i := (mem_filtration_iff v _ _).mp (projected_high (A.bound i))

theorem on_unit (i : ι) : A.down.linear (unit w i) = project r v (A.col i) := by
  apply Subtype.ext
  exact funext (A.down.column i)

theorem natural (x : Chain ι) :
    A.down.linear (project r w x) = project r v (A.act x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single p q =>
    obtain ⟨i,n⟩ := p
    rw [← Finsupp.smul_single_one]
    change A.down.linear (project r w (q • e i n)) = project r v (A.act (q • e i n))
    rw [map_smul (project r w),map_rat_smul A.down.linear,map_smul A.act,
      map_smul (project r v),project_e,map_smul,A.on_unit,
      A.act_e,project_translate]

theorem natural_act (x : Chain ι) :
    A.down.act (coordinates w (project r w x)) = coordinates v (project r v (A.act x)) := by
  rw [← Operator.coordinates_linear,A.natural]

end Matrix

theorem gen_base (w : ι → ℝ) (i : ι) (n : ℤ) :
    gen w (i,n) = scalar w (single n 1) (coordinates w (project r w (e i 0))) := by
  rw [project_base,unit, AddEquiv.apply_symm_apply,mul_gen,add_zero]

theorem descend_identity (d : Matrix r w v 0) (b : Matrix r v u 0)
    (H : Matrix r v w a) (K : Matrix r u v a)
    (h : ∀ x, d.act (H.act x) + K.act (b.act x) = x)
    (p : κ × ℤ) :
    d.down.act (H.down.act (gen v p)) + K.down.act (b.down.act (gen v p)) = gen v p := by
  obtain ⟨i,n⟩ := p
  rw [gen_base (r := r) v i n, H.down.commutes,d.down.commutes,b.down.commutes,
    K.down.commutes,← map_add,H.natural_act,d.natural_act,b.natural_act,K.natural_act,
    ← map_add,← map_add,h]

end
end WildKnot.Deck
