module

public import Simple.SquareTwist

@[expose] public section
/-!
# Finite chains in the cyclic cover

Complete a rational equivariant boundary matrix with period one by sending
the positive deck transformation to the monomial q. The finite hypothesis
of the lifting theorem can then be stated entirely over the rationals.
-/

namespace WildKnot.Chains.Lifting
noncomputable section

variable {ι κ ν : Type} {w : ι → ℝ} {v : κ → ℝ} {u : ν → ℝ}

theorem translate_finite (n : ℤ) (c : Deck.Chain ι) :
    translate n (finiteChain w c) = finiteChain w (Deck.translate n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p q =>
    obtain ⟨i,m⟩ := p
    rw [← Finsupp.smul_single_one]
    change translate n (finiteChain w (q • Deck.e i m)) =
      finiteChain w (Deck.translate n (q • Deck.e i m))
    rw [map_smul (finiteChain w),map_rat_smul (translate n),map_smul (Deck.translate n),map_smul (finiteChain w),Deck.translate_e]
    exact congrArg (q • ·) (mul_gen (w := w) i n m)

theorem finite_at (c : Deck.Chain ι) (i : ι) (n : ℤ) :
    (atIndex w i (finiteChain w c)).coeff n = c (i,n) := by
  rw [at_coeff,TauCeti.NovikovModule.ofFinsupp_apply_val]

/-- Complete a finite equivariant matrix over the cyclic cover. -/
def complete (d : Deck.Matrix 1 w v 0) : Operator w v 0 where
  entry i j := atIndex v j (finiteChain v (d.col i))
  finite i := by
    apply ((d.col i).support.finite_toSet.image Prod.fst).subset
    intro j hj
    let r := atIndex v j (finiteChain v (d.col i))
    refine ⟨(j,r.order),Finsupp.mem_support_iff.mpr ?_,rfl⟩
    rw [← finite_at (w := v)]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hj
  bound i j hj := by
    let r := atIndex v j (finiteChain v (d.col i))
    have hp : (j,r.order) ∈ (d.col i).support := by
      rw [Finsupp.mem_support_iff,← finite_at (w := v)]
      exact HahnSeries.coeff_order_eq_zero.not.mpr hj
    simpa [Deck.ht] using d.bound i (j,r.order) hp

theorem complete_act (d : Deck.Matrix 1 w v 0) (c : Deck.Chain ι) :
    (complete d).act (finiteChain w c) = finiteChain v (d.act c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p q =>
    obtain ⟨i,n⟩ := p
    rw [← Finsupp.smul_single_one]
    change (complete d).act (finiteChain w (q • Deck.e i n)) =
      finiteChain v (d.act (q • Deck.e i n))
    rw [map_smul,map_smul,map_smul,map_smul,Deck.Matrix.act_e,← translate_finite]
    apply congrArg (q • ·)
    apply ext_coord
    intro j
    change atIndex v j ((complete d).act (gen w (i,n))) =
      atIndex v j (scalar v _ (finiteChain v (d.col i)))
    rw [Operator.on_gen,at_scalar]
    rfl

/-- Strict height on an ordinary rational chain. -/
def Over (w : ι → ℝ) (a : ℝ) (c : Deck.Chain ι) : Prop :=
  ∀ p ∈ c.support, a < w p.1 + (p.2 : ℝ)

/-- The translated cycle bounds in the ordinary relative complex modulo
chains supported entirely above height two. -/
def OrdinaryStep (d : Deck.Matrix 1 w v 0) (B : Deck.Matrix 1 v u 0) : Prop :=
  ∀ c : Deck.Chain κ, Over v 0 c → Over u 2 (B.act c) →
    ∃ p : Deck.Chain ι, Over w 0 p ∧ Over v 2 (Deck.translate 1 c - d.act p)

variable {d : Deck.Matrix 1 w v 0} {B : Deck.Matrix 1 v u 0}

theorem OrdinaryStep.oneStep (hs : OrdinaryStep d B) : OneStep (complete d) (complete B) := by
  intro c hc hb
  rw [complete_act,above_finite_iff] at hb
  obtain ⟨p,hp,he⟩ := hs c ((above_finite_iff c).mp hc) hb
  refine ⟨p,(above_finite_iff p).mpr hp,?_⟩
  rw [translate_finite,complete_act,← map_sub,above_finite_iff]
  exact he

/-- Vanishing of completed homology from a condition only on ordinary finite
rational cycles and the chain identity for the twisted boundaries. -/
theorem OrdinaryStep.exact (hs : OrdinaryStep d B) (k : ι → κ → ℤ) (l : κ → ν → ℤ)
    (sq : ∀ p, (twist (complete B) l).linear ((twist (complete d) k).linear p) = 0) :
    Function.Exact (twist (complete d) k).linear (twist (complete B) l).linear :=
  exact_twist _ _ _ _ hs.oneStep sq

end
end WildKnot.Chains.Lifting
