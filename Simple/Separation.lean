module

public import Simple.Branch
public import Simple.OuterBound
public import Simple.WholeTube
public import Simple.Vanishing
public import Simple.Controlled
public import Simple.Invariant

@[expose] public section

/-!
# Continuum many inequivalent limit circles

A block of n+1 copies at a single degree gives at least n+1 independent
classes at that degree. Near any earlier core the rank is bounded, uniformly
in the degree, with the neighborhood allowed to depend on the degree.
-/

namespace WildKnot.Simple
open Set Filter Topology Module TauCeti TubeLift
noncomputable section

abbrev Branch := Clasp.Candidate Clasp.Wall.framing

private theorem stage_valid (a : Branch) (n : ℕ) :
    AngularAxis.valid (a.stages n).core AngularAxis.standard := by
  have hw := core_winds (P := Clasp.tube) (θ := Clasp.Wall.framing) a.branch (Nat.zero_le n)
  rw [show a.stages 0 = start from a.branch.start] at hw
  obtain ⟨q,f,hq,hf,_⟩ := hw
  refine ⟨?_,f,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [← hq]
    exact (AngularAxis.standard_chart _).1
  · intro x
    rw [← hq]
    exact (AngularAxis.standard_chart _).2.trans (hf x)

/-- The rank bound is chosen before the exponent. Once the exponent is
specified, sufficiently small future motion guarantees both finiteness and
this bound. The implication is vacuous for stages outside the chosen axis. -/
theorem at_core (s : Stage) :
    ∃ N : ℕ, ∀ r : ℕ, ∃ k : ℕ, ∀ L : Curves, AngularAxis.valid s.core AngularAxis.standard →
      dist L s.core ≤ (1/2:ℝ)^k → IsEmbedding L →
      Module.Finite Coeff (Energy.system L AngularAxis.standard (r+1)).H₁ ∧
        counts L AngularAxis.standard r ≤ N := by
  by_cases hv : AngularAxis.valid s.core AngularAxis.standard
  · obtain ⟨W,H,g,B,fit,hi,hq,hb,ha,rooms,hc,hp,hj,hu⟩ :=
      wholeTube s (K := s.core) (fun _ => rfl) hv
    obtain ⟨N,hN⟩ := outerBound hi hq g hb ha rooms fit
      (fun h f e hr cost p h' => tube_vanish hc hp hj hu h f e hr cost p h')
    refine ⟨N,fun r => ?_⟩
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hN (r+1) (Nat.succ_pos r))
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ) < 1 by norm_num)
    exact ⟨k,fun _ _ hd => he (Metric.mem_ball.mpr (hd.trans_lt hk))⟩
  · exact ⟨0,fun _ => ⟨0,fun _ h => (hv h).elim⟩⟩

def finiteRanks (a : Branch) : Prop :=
  ∀ n : ℕ, Module.Finite Coeff (Energy.system a.knot AngularAxis.standard (n+1)).H₁

def index (a : Branch) (n : ℕ) := (a.stages (n+1)).degree - 1

theorem at_block (a : Branch) (finite : finiteRanks a) (n : ℕ) :
    n+1 ≤ counts a.knot AngularAxis.standard (index a n) := by
  have hp : 0 < (a.stages (n+1)).degree :=
    (Nat.zero_le _).trans_lt (a.branch.degrees (Nat.lt_succ_self n))
  have hf := finite (index a n)
  unfold counts index
  unfold index at hf
  rw [Nat.sub_add_cancel hp] at hf ⊢
  obtain ⟨f,inj⟩ := Clasp.branch_injection a n
  exact block_lower_bound _ f inj

/-- Choose the tail after stage n small enough also to ensure finiteness
at the n-th exponent. This imposes only one additional bound at each step. -/
theorem branches :
    ∃ a : Words → Branch, (∀ x, finiteRanks (a x)) ∧
      ∀ x y, Isotopic (a x).knot (a y).knot → x = y := by
  choose N k bound using at_core
  obtain ⟨st,limit,same,H⟩ := controlled (Clasp.construction Clasp.Wall.framing)
    (fun n s => k s n)
  let b : Choices → Branch := fun c => ⟨st c,limit c,(H c).1,(H c).2.1⟩
  have pow {i j : ℕ} (h : i ≤ j) : (1/2:ℝ)^j ≤ (1/2:ℝ)^i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have fin (c : Choices) : finiteRanks (b c) := by
    intro n
    exact (bound (st c n) n (limit c) (stage_valid (b c) n)
      (((H c).2.2 n).trans (pow (le_max_left _ _))) (H c).1).1
  have test : Tests (fun c => index (b c))
      (fun c => counts (limit c) AngularAxis.standard) := by
    refine ⟨?_,fun c => at_block (b c) (fin c),?_⟩
    · intro c d n h
      change (st c (n+1)).degree - 1 = (st d (n+1)).degree - 1
      rw [same h]
    intro c n
    refine ⟨N (st c n),fun r => ?_⟩
    filter_upwards [eventually_ge_atTop (k (st c n) r)] with j hj d e ek
    have hd := (H d).2.2 n
    rw [ek,← same e] at hd
    exact (bound (st c n) r (limit d) (stage_valid (b c) n)
      (hd.trans (pow (hj.trans (le_max_right _ _)))) (H d).1).2
  obtain ⟨f,hf⟩ := test.separate
  exact ⟨fun x => b (f x),fun x => fin (f x),fun x y e =>
    hf x y (invariant (b (f x)).valid (b (f y)).valid e)⟩

end
end WildKnot.Simple
