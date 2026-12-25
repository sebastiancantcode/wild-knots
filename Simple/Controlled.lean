module

public import Simple.Fusion
public import WildKnot.Nested

@[expose] public section

/-!
# A family of nested solid tori

We adapt the convergence argument in WildKnot.Nested. At step n the choice k
imposes the additional bound 2⁻ᵏ on the entire remaining motion of the core.
A prescribed bound depending on the current stage is imposed simultaneously.
The first n solid tori are fixed before k is chosen.
-/

namespace WildKnot.Simple
open Set Filter Topology
noncomputable section
variable {S : Type} (D : Scheme S)

private structure State (n : ℕ) where
  stage : S
  radius : ℝ
  pos : 0 < radius
  safe : ∀ x y, (1/2 : ℝ)^n ≤ dist x y →
    4 * radius ≤ dist (D.core stage x) (D.core stage y)

private theorem chooseState (n : ℕ) (s : S) (r : ℝ) (hr : 0 < r) :
    ∃ a : State D n, a.stage = s ∧ a.radius ≤ r := by
  obtain ⟨d,hd,hs⟩ := separation (D.emb s) (show 0 < (1/2 : ℝ)^n by positivity)
  refine ⟨⟨s, min d r, lt_min hd hr, ?_⟩, rfl, min_le_right _ _⟩
  intro x y hxy
  exact le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)) (hs _ _ hxy)

private def budget (k : ℕ) : ℝ := (1/2 : ℝ)^k

private theorem advance (n : ℕ) (a : State D n) (k : ℕ) :
    ∃ b : State D (n+1),
      D.step (n+1) a.stage b.stage ∧ D.degree a.stage < D.degree b.stage ∧
      D.tube b.stage ⊆ D.tube a.stage ∧ b.radius ≤ a.radius / 2 ∧
      (∀ x, dist (D.core a.stage x) (D.core b.stage x) ≤ a.radius / 2) ∧
      (∀ y ∈ D.tube b.stage, ∃ x, dist y (D.core a.stage x) ≤ a.radius / 2) ∧
      b.radius ≤ budget k / 2 ∧ ∀ x, dist (D.core a.stage x) (D.core b.stage x) ≤ budget k / 2 := by
  have h := lt_min (half_pos a.pos) (half_pos (show 0 < budget k by unfold budget; positivity))
  obtain ⟨s,hs,hd,ht,hc,hw⟩ := D.insert n a.stage _ h
  obtain ⟨b,hb,hr⟩ := chooseState D (n+1) s _ h
  subst s
  refine ⟨b,hs,hd,ht,(le_min_iff.mp hr).1,fun x => (le_min_iff.mp (hc x)).1,?_,
    (le_min_iff.mp hr).2,fun x => (le_min_iff.mp (hc x)).2⟩
  intro y hy
  obtain ⟨x,hx⟩ := hw y hy
  exact ⟨x,(le_min_iff.mp hx).1⟩

/-- Future controls affect the limit but cannot change any previous stage. -/
theorem controlled (guard : ℕ → S → ℕ) :
    ∃ (st : Choices → ℕ → S) (limit : Choices → Curves),
      (∀ {a b n}, Agree n a b → st a n = st b n) ∧
      ∀ a, IsEmbedding (limit a) ∧ D.Branch (st a) (limit a) ∧
        ∀ n, dist (limit a) (D.core (st a n)) ≤ (1/2 : ℝ)^(max (guard n (st a n)) (a n)) := by
  obtain ⟨a₀,hs,hr⟩ := chooseState D 0 D.start 1 one_pos
  choose next hn using advance D
  let advance' (n : ℕ) (v : State D n) (k : ℕ) := next n v (max (guard n v.stage) k)
  let states (c : Choices) := Nat.rec (motive := State D) a₀ (fun n v => advance' n v (c n))
  have same {c d : Choices} {n : ℕ} (e : Agree n c d) : states c n = states d n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change advance' n (states c n) (c n) = advance' n (states d n) (d n)
      rw [ih (fun i hi => e i (Nat.lt_succ_of_lt hi)),e n (Nat.lt_succ_self _)]
  let st (c : Choices) (n : ℕ) := (states c n).stage
  suffices ∀ c, ∃ K : Curves, IsEmbedding K ∧ D.Branch (st c) K ∧
      ∀ n, dist K (D.core (st c n)) ≤ budget (max (guard n (st c n)) (c n)) by
    choose K hK using this
    exact ⟨st,K,fun e => congrArg (fun s => s.stage) (same e),hK⟩
  intro c
  let a := states c
  let k (n : ℕ) := max (guard n (st c n)) (c n)
  have step (n : ℕ) := hn n (a n) (k n)
  let u (n : ℕ) := (a n).stage
  let r (n : ℕ) := (a n).radius
  let f (n : ℕ) : Curves := D.core (u n)
  have half (n : ℕ) : r (n+1) ≤ r n / 2 := (step n).2.2.2.1
  have move (n : ℕ) (x : Circle) : dist (f n x) (f (n+1) x) ≤ r n / 2 :=
    (step n).2.2.2.2.1 x
  have geo (n : ℕ) : r n ≤ (1/2 : ℝ)^n := by
    induction n with
    | zero => rw [pow_zero]; exact hr
    | succ n ih => rw [pow_succ]; linarith [half n]
  have small : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (fun n => (a n).pos.le) geo
  have cauchy (x : Circle) : CauchySeq (fun n => f n x) :=
    cauchySeq_of_le_geometric (1/2) 1 (by norm_num)
      (fun n => by have hp : 0 < r n := (a n).pos; linarith [move n x, geo n])
  choose K hK using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  have tail (n : ℕ) (x : Circle) : dist (f n x) (K x) ≤ r n := by
    have bound (m : ℕ) (hm : n ≤ m) : dist (f n x) (f m x) + r m ≤ r n := by
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ m _ ih =>
        linarith [dist_triangle (f n x) (f m x) (f (m+1) x), move m x, half m]
    apply le_of_tendsto ((tendsto_const_nhds (x := f n x)).dist (hK x))
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (le_add_of_nonneg_right (a m).pos.le).trans (bound m hm)
  have uniform : TendstoUniformly (fun n x => f n x) K atTop := by
    refine Metric.tendstoUniformly_iff.mpr ?_
    intro ε hε
    filter_upwards [small.eventually (gt_mem_nhds hε)] with n hn'
    intro x
    rw [dist_comm]
    exact (tail n x).trans_lt hn'
  have cont := uniform.continuous (Eventually.frequently (Eventually.of_forall
    (fun n => (f n).continuous)))
  have inj : Function.Injective K := by
    intro x y he
    by_contra hxy
    obtain ⟨n,hn'⟩ := exists_pow_lt_of_lt_one (dist_pos.mpr hxy) (show (1/2 : ℝ) < 1 by norm_num)
    have hsep : 4 * r n ≤ dist (f n x) (f n y) := (a n).safe x y hn'.le
    have ht := tail n x
    rw [he] at ht
    have hp : 0 < r n := (a n).pos
    linarith [tail n y, dist_triangle_right (f n x) (f n y) (K y)]
  have sub : Antitone (fun n => D.tube (u n)) :=
    antitone_nat_of_succ_le (fun n => (step n).2.2.1)
  refine ⟨⟨K,cont⟩, (cont.isClosedEmbedding inj).isEmbedding, ⟨hs, fun n => (step n).1,
    strictMono_nat_of_lt_succ (fun n => (step n).2.1), sub, uniform, ?_⟩, ?_⟩
  case refine_2 =>
    intro n
    apply (ContinuousMap.dist_le (show 0 ≤ budget (max (guard n (st c n)) (c n)) by unfold budget; positivity)).mpr
    intro x
    have rad : r (n+1) ≤ budget (k n) / 2 := (step n).2.2.2.2.2.2.1
    have delta : dist (f n x) (f (n+1) x) ≤ budget (k n) / 2 := (step n).2.2.2.2.2.2.2 x
    change dist (K x) (f n x) ≤ budget (k n)
    rw [dist_comm]
    linarith [dist_triangle (f n x) (f (n+1) x) (K x), tail (n+1) x]
  change range K = ⋂ n, D.tube (u n)
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    refine mem_iInter.mpr (fun n => (D.closed _).mem_of_tendsto (hK x) ?_)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact sub hm (D.inside (u m) x)
  · intro hy
    rw [← (isCompact_range cont).isClosed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨n,hl⟩ := (small.eventually (gt_mem_nhds (half_pos hε))).exists
    change r n < ε / 2 at hl
    obtain ⟨x,hx⟩ := (step n).2.2.2.2.2.1 y (mem_iInter.mp hy (n+1))
    change dist y (f n x) ≤ r n / 2 at hx
    exact ⟨K x, mem_range_self x, by linarith [tail n x, dist_triangle y (f n x) (K x)]⟩

end
end WildKnot.Simple
