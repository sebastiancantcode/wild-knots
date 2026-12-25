module

public import WildKnot.Contraction
public import WildKnot.Subcomplex

@[expose] public section

/-!
# Twisted incidences and a finite criterion for acyclicity

A simplicial local system assigns an integer to a face incidence. Its cocycle
condition says that the total transport from a simplex to a codimension-two
face is independent of the intermediate face. The two copies of a face then
still cancel after twisting.
-/

namespace WildKnot.Deck
open Chains
noncomputable section

variable {ι κ J : Type} {r : ℕ} {w : ι → ℝ} {v : κ → ℝ} {u : J → ℝ}

theorem sum_columns (g : Operator w v 0) (x : space w)
    (S : Finset ι) (hS : ∀ i, x.val i ≠ 0 → i ∈ S) (j : κ) :
    (g.linear x).val j = ∑ i ∈ S, x.val i * g.entry i j := by
  classical
  have he : x = ∑ i ∈ S, x.val i • unit w i := by
    apply Subtype.ext
    funext i
    rw [Submodule.coe_sum,Finset.sum_apply]
    simp only [Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,unit_val]
    by_cases hi : i ∈ S
    · simp [hi]
    · have hx : x.val i = 0 := by_contra fun hn => hi (hS i hn)
      simp [hi,hx]
  conv_lhs => rw [he,map_sum]
  rw [Submodule.coe_sum, Finset.sum_apply]
  simp only [map_smul,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,unit,g.column]

variable (d : Matrix r w v 0) (g : Matrix r v u 0)

/-- This is a finite test at each original simplex. -/
def Flat (k : ι → κ → ℤ) (l : κ → J → ℤ) : Prop :=
  ∀ i h, ∃ m : ℤ, ∀ j, d.down.entry i j ≠ 0 → g.down.entry j h ≠ 0 →
    k i j + l j h = m

theorem twisted_square (hchain : ∀ i, g.act (d.col i) = 0)
    {k : ι → κ → ℤ} {l : κ → J → ℤ} (flat : Flat d g k l) : Square d g k l := by
  classical
  intro i
  apply Subtype.ext
  funext h
  obtain ⟨m,hm⟩ := flat i h
  let S := (d.down.finite i).toFinset
  have hs : ∀ j, (d.down.linear (unit w i)).val j ≠ 0 → j ∈ S := by
    intro j
    rw [unit, Operator.column]
    exact (d.down.finite i).mem_toFinset.mpr
  have ht : ∀ j, ((d.down.twist k).linear (unit w i)).val j ≠ 0 → j ∈ S := by
    intro j
    rw [unit, Operator.column]
    exact fun he => (d.down.finite i).mem_toFinset.mpr (left_ne_zero_of_mul he)
  have hz : g.down.linear (d.down.linear (unit w i)) = 0 := by
    rw [d.on_unit,g.natural,hchain,map_zero]
  have hsum := sum_columns g.down _ S hs h
  rw [hz] at hsum
  rw [sum_columns _ _ S ht]
  calc
    _ = (∑ j ∈ S, (d.down.linear (unit w i)).val j * g.down.entry j h) * t ^ m := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [unit, Operator.column, Operator.column]
      simp only [Operator.twist]
      by_cases hd : d.down.entry i j = 0
      · simp [hd]
      by_cases hg : g.down.entry j h = 0
      · simp [hg]
      rw [← hm j hd hg,zpow_add₀ t_ne]
      ring
    _ = _ := by rw [← hsum]; exact zero_mul _

theorem square_upstairs (hchain : ∀ i, g.act (d.col i) = 0) :
    ∀ x, g.act (d.act x) = 0 := by
  have he : g.act.comp d.act = 0 := by
    apply linear_ext
    intro i n
    rw [LinearMap.comp_apply,Matrix.act_e,g.equivariant,hchain,map_zero]
    rfl
  exact fun x => DFunLike.congr_fun he x

/-- Arbitrary sets of simplices are allowed. The only metric hypotheses in
these data are the nondecreasing boundary heights in the three matrices. -/
structure Skeleton (r : ℕ) where
  I₃ : Type
  I₂ : Type
  I₁ : Type
  I₀ : Type
  w₃ : I₃ → ℝ
  w₂ : I₂ → ℝ
  w₁ : I₁ → ℝ
  w₀ : I₀ → ℝ
  d₃ : Matrix r w₃ w₂ 0
  d₂ : Matrix r w₂ w₁ 0
  d₁ : Matrix r w₁ w₀ 0
  k₃ : I₃ → I₂ → ℤ
  k₂ : I₂ → I₁ → ℤ
  k₁ : I₁ → I₀ → ℤ
  chain₃ : ∀ i, d₂.act (d₃.col i) = 0
  chain₂ : ∀ i, d₁.act (d₂.col i) = 0
  flat₃ : Flat d₃ d₂ k₃ k₂
  flat₂ : Flat d₂ d₁ k₂ k₁

namespace Skeleton
variable (D : Skeleton r)

def cells : Cells where
  I₂ := D.I₂
  I₁ := D.I₁
  I₀ := D.I₀
  w₂ := D.w₂
  w₁ := D.w₁
  w₀ := D.w₀
  d₂ := D.d₂.down.twist D.k₂
  d₁ := D.d₁.down.twist D.k₁
  sq := (twisted_square _ _ D.chain₂ D.flat₂).on_gen

/-- The only filling hypotheses on the skeleton are on finite rational chains. -/
structure Cuts : Prop where
  c₀ : Cut D.d₁ (zero r D.w₀ emptyWeight 0)
  c₁ : Cut D.d₂ D.d₁
  c₂ : Cut D.d₃ D.d₂

variable {D} (C : D.Cuts)

namespace Cuts

include C in
theorem partial_contraction :
    ∃ (H : Matrix r D.w₁ D.w₂ (-(2/8))) (K : Matrix r D.w₀ D.w₁ (-(1/8))),
      Contracts D.d₂ D.d₁ H K := degree_one C.c₀ C.c₁

include C in
theorem top_contraction :
    ∃ (H : Matrix r D.w₂ D.w₃ (-(3/8))) (K : Matrix r D.w₁ D.w₂ (-(2/8))),
      Contracts D.d₃ D.d₂ H K :=
  degree_two C.c₀ C.c₁ C.c₂ (square_upstairs _ _ D.chain₂)

def filling : FillingData :=
  data C.partial_contraction.choose_spec.choose_spec (by norm_num) (by norm_num)
    (twisted_square _ _ D.chain₂ D.flat₂)

def upper : FillingData :=
  data C.top_contraction.choose_spec.choose_spec (by norm_num) (by norm_num)
    (twisted_square _ _ D.chain₃ D.flat₃)

include C in
theorem acyclic :
    Function.Surjective D.cells.d₁.linear ∧
    Function.Exact D.cells.d₂.linear D.cells.d₁.linear ∧
    Function.Exact (D.d₃.down.twist D.k₃).linear D.cells.d₂.linear := by
  refine ⟨?_, C.filling.exact_laurent, C.upper.exact_laurent⟩
  let b := zero r D.w₀ emptyWeight 0
  let K := zero r emptyWeight D.w₀ 0
  obtain ⟨H,hH⟩ := step_zero C.c₀
  have con : Contracts D.d₁ b H K := fun x => by simp [hH,K]
  have sq : Square D.d₁ b D.k₁ (fun _ _ => 0) :=
    fun _ => Subtype.ext (funext fun i : Empty => i.elim)
  let A := data con (by norm_num) (by norm_num) sq
  intro x
  exact (A.exact_laurent x).mp (Subtype.ext (funext fun i : Empty => i.elim))

end Cuts
end Skeleton
end
end WildKnot.Deck
