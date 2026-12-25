module

public import WildKnot.GraphPower
public import WildKnot.GraphTwist

@[expose] public section

/-!
# Normalizing powers of the deck difference

When all three cut arguments give fillings of translation differences,
the resulting homotopy contracts the cube of the difference. Every
positive deck exponent lets us divide by that cube without any loss of
weight. The argument below works for arbitrary powers.
-/

namespace WildKnot.Deck
open Chains HahnSeries
noncomputable section

variable {ι κ J : Type} {r : ℕ} {w : ι → ℝ} {v : κ → ℝ} {u : J → ℝ} {a : ℝ}

theorem project_difference_iterate (r : ℕ) (w : ι → ℝ) (m : ℕ) (x : Chain ι) :
    project r w (difference^[m] x) = (1 - s r)^m • project r w x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply',difference,map_sub,project_translate,zpow_one,ih]
    apply Subtype.ext
    funext i
    simp only [Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,pow_succ]
    ring

namespace Matrix

variable (A : Matrix r w v a)

def powerDown (hr : 0 < r) (m : ℕ) : Operator w v a where
  entry i j := ((1 - s r)^m)⁻¹ * A.down.entry i j
  finite i := (A.down.finite i).subset fun _ hj => right_ne_zero_of_mul hj
  bound i j hn := by
    obtain ⟨hq,hc⟩ := mul_ne_zero_iff.mp hn
    rw [order_mul hq hc, ← inv_pow, order_pow, graph_inverse_order hr, smul_zero, zero_add]
    exact A.down.bound i j hc

theorem powerDown_act (hr : 0 < r) (m : ℕ) (x : Expanded w) :
    (A.powerDown hr m).act x = scalar v ((1 - s r)^m)⁻¹ (A.down.act x) := by
  have eq : (A.powerDown hr m).act.toAddMonoidHom =
      (scalar v ((1 - s r)^m)⁻¹).comp A.down.act.toAddMonoidHom := by
    apply by_gen
    · exact (A.powerDown hr m).continuous_act
    · exact (scalar_cont v ((1 - s r)^m)⁻¹).comp A.down.continuous_act
    rintro ⟨i,n⟩
    apply ext_coord
    intro j
    change atIndex v j ((A.powerDown hr m).act (gen w (i,n))) =
      atIndex v j (scalar v ((1 - s r)^m)⁻¹ (A.down.act (gen w (i,n))))
    rw [at_scalar,Operator.on_gen,Operator.on_gen]
    simp only [powerDown]
    ring
  exact DFunLike.congr_fun eq x

end Matrix

theorem power_descend_identity (hr : 0 < r) (m : ℕ) (d : Matrix r w v 0) (b : Matrix r v u 0)
    (H : Matrix r v w a) (K : Matrix r u v a)
    (h : ∀ x, d.act (H.act x) + K.act (b.act x) = difference^[m] x)
    (p : κ × ℤ) :
    d.down.act ((H.powerDown hr m).act (gen v p)) +
      (K.powerDown hr m).act (b.down.act (gen v p)) = gen v p := by
  obtain ⟨i,n⟩ := p
  rw [gen_base (r := r) v i n, H.powerDown_act, K.powerDown_act,
    d.down.commutes, ← map_add, H.down.commutes,d.down.commutes,b.down.commutes,
    K.down.commutes,← map_add,H.natural_act,d.natural_act,b.natural_act,K.natural_act,
    ← map_add,← map_add,h,project_difference_iterate]
  apply ext_coord
  intro j
  simp only [at_scalar,at_coord,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  rw [mul_left_comm, ← mul_assoc ((1-s r)^m)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero m (graph_factor_ne hr)), one_mul]

def powerData (hr : 0 < r) {m : ℕ} {a b : ℝ} {d : Matrix r w v 0} {g : Matrix r v u 0}
    {H : Matrix r v w a} {K : Matrix r u v b}
    (con : GraphPowerContracts m d g H K) (ha : -(3/8) ≤ a) (hb : -(3/8) ≤ b)
    {k : ι → κ → ℤ} {l : κ → J → ℤ} (sq : Square d g k l) : FillingData where
  upper := ι
  middle := κ
  lower := J
  w := w
  v := v
  u := u
  d := d.down
  b := g.down
  H := (H.relax ha).powerDown hr m
  K := (K.relax hb).powerDown hr m
  k := k
  l := l
  sq := sq.on_gen
  contract := power_descend_identity hr m d g (H.relax ha) (K.relax hb) con

namespace Skeleton.PowerCuts

variable {D : Skeleton r} (C : D.PowerCuts)

def filling (hr : 0 < r) : FillingData :=
  powerData hr C.homotopy.choose_spec.choose_spec.choose_spec.2.1 (by norm_num) (by norm_num)
    (twisted_square _ _ D.chain₂ D.flat₂)

def upper (hr : 0 < r) : FillingData :=
  powerData hr C.homotopy.choose_spec.choose_spec.choose_spec.1 (by norm_num) (by norm_num)
    (twisted_square _ _ D.chain₃ D.flat₃)

/-- Both contraction equations share the same operator on one-chains. -/
theorem middle_eq (hr : 0 < r) : (C.filling hr).H = (C.upper hr).K := rfl

include C in
theorem acyclic (hr : 0 < r) :
    Function.Surjective D.cells.d₁.linear ∧
    Function.Exact D.cells.d₂.linear D.cells.d₁.linear ∧
    Function.Exact (D.d₃.down.twist D.k₃).linear D.cells.d₂.linear := by
  refine ⟨?_, (C.filling hr).exact_laurent, (C.upper hr).exact_laurent⟩
  let b := zero r D.w₀ emptyWeight 0
  let K := zero r emptyWeight D.w₀ 0
  obtain ⟨_,_,H,_,_,hH⟩ := C.homotopy
  have con : GraphPowerContracts 3 D.d₁ b H K := fun x => by simp [hH,K]
  have sq : Square D.d₁ b D.k₁ (fun _ _ => 0) :=
    fun _ => Subtype.ext (funext fun i : Empty => i.elim)
  let A := powerData hr con (by norm_num) (by norm_num) sq
  intro x
  exact (A.exact_laurent x).mp (Subtype.ext (funext fun i : Empty => i.elim))

end Skeleton.PowerCuts
end
end WildKnot.Deck
