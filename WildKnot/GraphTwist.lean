module

public import WildKnot.GraphDeck

@[expose] public section

/-!
# The graph homotopy after specialization

Upstairs one fills the difference of a relative cycle and its translate.
Downstairs this gives a factor of 1 - s(r). For every positive period its
inverse preserves the weight bound, so the existing perturbation and
completed filling theorems apply with exactly their original constants.
-/

namespace WildKnot.Deck
open Chains HahnSeries
noncomputable section

variable {ι κ J : Type} {r : ℕ} {w : ι → ℝ} {v : κ → ℝ} {u : J → ℝ} {a : ℝ}

theorem graph_factor_coeff (hr : 0 < r) : (1 - s r).coeff 0 = 1 := by
  have hs : (s r).coeff 0 = 0 := by
    by_contra h
    have ho := order_le_of_coeff_ne_zero h
    rw [s_order] at ho
    omega
  simp [hs]

theorem graph_factor_ne (hr : 0 < r) : 1 - s r ≠ 0 := by
  intro he
  simpa [he] using graph_factor_coeff hr

theorem graph_inverse_order (hr : 0 < r) : ((1 - s r)⁻¹).order = 0 := by
  have h : (1 - s r).order = 0 := by
    apply le_antisymm
    · apply order_le_of_coeff_ne_zero
      rw [graph_factor_coeff hr]
      exact one_ne_zero
    · have ha := min_order_le_order_add (x := (1 : Coeff)) (y := -s r)
        (by rw [← sub_eq_add_neg]; exact graph_factor_ne hr)
      rw [order_one, order_neg, s_order, min_eq_left (by omega), ← sub_eq_add_neg] at ha
      exact ha
  have e := order_mul (graph_factor_ne hr) (inv_ne_zero (graph_factor_ne hr))
  simpa [mul_inv_cancel₀ (graph_factor_ne hr),h] using e.symm

namespace Matrix

variable (A : Matrix r w v a)

def graphDown (hr : 0 < r) : Operator w v a where
  entry i j := (1 - s r)⁻¹ * A.down.entry i j
  finite i := (A.down.finite i).subset fun _ hj => right_ne_zero_of_mul hj
  bound i j hn := by
    obtain ⟨hq,hc⟩ := mul_ne_zero_iff.mp hn
    rw [order_mul hq hc, graph_inverse_order hr, zero_add]
    exact A.down.bound i j hc

theorem graphDown_act (hr : 0 < r) (x : Expanded w) :
    (A.graphDown hr).act x = scalar v (1 - s r)⁻¹ (A.down.act x) := by
  have eq : (A.graphDown hr).act.toAddMonoidHom =
      (scalar v (1 - s r)⁻¹).comp A.down.act.toAddMonoidHom := by
    apply by_gen
    · exact (A.graphDown hr).continuous_act
    · exact (scalar_cont v (1 - s r)⁻¹).comp A.down.continuous_act
    rintro ⟨i,n⟩
    apply ext_coord
    intro j
    change atIndex v j ((A.graphDown hr).act (gen w (i,n))) =
      atIndex v j (scalar v (1 - s r)⁻¹ (A.down.act (gen w (i,n))))
    rw [at_scalar,Operator.on_gen,Operator.on_gen]
    simp only [graphDown]
    ring
  exact DFunLike.congr_fun eq x

end Matrix

theorem graph_descend_identity (hr : 0 < r) (d : Matrix r w v 0) (b : Matrix r v u 0)
    (H : Matrix r v w a) (K : Matrix r u v a)
    (h : ∀ x, d.act (H.act x) + K.act (b.act x) = x - translate 1 x)
    (p : κ × ℤ) :
    d.down.act ((H.graphDown hr).act (gen v p)) +
      (K.graphDown hr).act (b.down.act (gen v p)) = gen v p := by
  obtain ⟨i,n⟩ := p
  rw [gen_base (r := r) v i n, H.graphDown_act, K.graphDown_act,
    d.down.commutes, ← map_add, H.down.commutes,d.down.commutes,b.down.commutes,
    K.down.commutes,← map_add,H.natural_act,d.natural_act,b.natural_act,K.natural_act,
    ← map_add,← map_add,h,map_sub,project_translate,zpow_one]
  apply ext_coord
  intro j
  simp only [at_scalar,at_coord,Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
  rw [show ∀ z : Coeff, z - s r * z = (1 - s r) * z by intro z; ring]
  rw [mul_left_comm, ← mul_assoc (1-s r)⁻¹, inv_mul_cancel₀ (graph_factor_ne hr), one_mul]

def graphData (hr : 0 < r) {a b : ℝ} {d : Matrix r w v 0} {g : Matrix r v u 0}
    {H : Matrix r v w a} {K : Matrix r u v b}
    (con : GraphContracts d g H K) (ha : -(3/8) ≤ a) (hb : -(3/8) ≤ b)
    {k : ι → κ → ℤ} {l : κ → J → ℤ} (sq : Square d g k l) : FillingData where
  upper := ι
  middle := κ
  lower := J
  w := w
  v := v
  u := u
  d := d.down
  b := g.down
  H := (H.relax ha).graphDown hr
  K := (K.relax hb).graphDown hr
  k := k
  l := l
  sq := sq.on_gen
  contract := graph_descend_identity hr d g (H.relax ha) (K.relax hb) con

namespace Skeleton.GraphCuts

variable {D : Skeleton r} (C : D.GraphCuts)

def filling (hr : 0 < r) : FillingData :=
  graphData hr C.homotopy.choose_spec.choose_spec.choose_spec.2.1 (by norm_num) (by norm_num)
    (twisted_square _ _ D.chain₂ D.flat₂)

def upper (hr : 0 < r) : FillingData :=
  graphData hr C.homotopy.choose_spec.choose_spec.choose_spec.1 (by norm_num) (by norm_num)
    (twisted_square _ _ D.chain₃ D.flat₃)

include C in
theorem acyclic (hr : 0 < r) :
    Function.Surjective D.cells.d₁.linear ∧
    Function.Exact D.cells.d₂.linear D.cells.d₁.linear ∧
    Function.Exact (D.d₃.down.twist D.k₃).linear D.cells.d₂.linear := by
  refine ⟨?_, (C.filling hr).exact_laurent, (C.upper hr).exact_laurent⟩
  let b := zero r D.w₀ emptyWeight 0
  let K := zero r emptyWeight D.w₀ 0
  obtain ⟨H,hH⟩ := step_zero C.c₀
  have con : Contracts D.d₁ b H K := fun x => by simp [hH,K]
  have sq : Square D.d₁ b D.k₁ (fun _ _ => 0) :=
    fun _ => Subtype.ext (funext fun i : Empty => i.elim)
  let A := data con (by norm_num) (by norm_num) sq
  intro x
  exact (A.exact_laurent x).mp (Subtype.ext (funext fun i : Empty => i.elim))

end Skeleton.GraphCuts
end
end WildKnot.Deck
