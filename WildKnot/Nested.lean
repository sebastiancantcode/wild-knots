module

public import WildKnot.Obstruction
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

/-!
# The limiting embedding

The only existence hypothesis here concerns a **single finite block** of insertions.
The proof chooses a branch recursively. The radius at stage n is small enough to
separate all pairs at distance at least 2⁻ⁿ. Subsequent radii decrease by a factor
of at least two. This replaces the list of all previous separation constraints.
-/

open Filter Topology Set

namespace WildKnot

theorem separation {X Y : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y, r ≤ dist x y → 4 * d ≤ dist (f x) (f y) := by
  let S : Set (X × X) := {p | r ≤ dist p.1 p.2}
  have hc : IsCompact S :=
    (isClosed_le continuous_const (continuous_fst.dist continuous_snd)).isCompact
  by_cases h : S.Nonempty
  · have cont : Continuous (fun p : X × X => dist (f p.1) (f p.2)) :=
      (hf.continuous.comp continuous_fst).dist (hf.continuous.comp continuous_snd)
    obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn h cont.continuousOn
    have hn : p.1 ≠ p.2 := dist_pos.mp (hr.trans_le hp)
    have hd := dist_pos.mpr (hf.injective.ne hn)
    refine ⟨dist (f p.1) (f p.2) / 4, by positivity, fun x y hxy => ?_⟩
    have hm : dist (f p.1) (f p.2) ≤ dist (f x) (f y) :=
      hmin (show (x,y) ∈ S from hxy)
    linarith
  · exact ⟨1, one_pos, fun x y hxy => (h ⟨(x,y),hxy⟩).elim⟩

/-- An abstract family of finite stages. The initial stage, allowed steps and degree
are part of the data, so they can record which insertions were made. -/
structure Scheme (S : Type*) where
  start : S
  core : S → Curves
  tube : S → Set (ℂ × ℝ)
  degree : S → ℕ
  step : ℕ → S → S → Prop
  emb : ∀ s, IsEmbedding (core s)
  inside : ∀ s x, core s x ∈ tube s
  closed : ∀ s, IsClosed (tube s)
  insert : ∀ (n : ℕ) (s : S) (ε : ℝ), 0 < ε →
    ∃ u : S, step (n+1) s u ∧ degree s < degree u ∧ tube u ⊆ tube s ∧
      (∀ x, dist (core s x) (core u x) ≤ ε) ∧
      (∀ y ∈ tube u, ∃ x, dist y (core s x) ≤ ε)

namespace Scheme

variable {S : Type*} (D : Scheme S)

/-- A branch has one stage per completed block. -/
structure Branch (u : ℕ → S) (K : Curves) : Prop where
  start : u 0 = D.start
  step : ∀ n, D.step (n+1) (u n) (u (n+1))
  degrees : StrictMono (fun n => D.degree (u n))
  nested : Antitone (fun n => D.tube (u n))
  limit : TendstoUniformly (fun n => D.core (u n)) K atTop
  image : range K = ⋂ n, D.tube (u n)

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

private theorem advance (n : ℕ) (a : State D n) :
    ∃ b : State D (n+1),
      D.step (n+1) a.stage b.stage ∧ D.degree a.stage < D.degree b.stage ∧
      D.tube b.stage ⊆ D.tube a.stage ∧ b.radius ≤ a.radius / 2 ∧
      (∀ x, dist (D.core a.stage x) (D.core b.stage x) ≤ a.radius / 2) ∧
      (∀ y ∈ D.tube b.stage, ∃ x, dist y (D.core a.stage x) ≤ a.radius / 2) := by
  have h := half_pos a.pos
  obtain ⟨s,hs,hd,ht,hc,hw⟩ := D.insert n a.stage _ h
  obtain ⟨b,hb,hr⟩ := D.chooseState (n+1) s _ h
  subst s
  exact ⟨b,hs,hd,ht,hr,hc,hw⟩

/-- Finite-stage placement implies an infinite branch whose intersection is an
embedded circle, with the specified parametrization obtained as a uniform limit. -/
theorem exists_branch : ∃ (u : ℕ → S) (K : Curves), IsEmbedding K ∧ D.Branch u K := by
  obtain ⟨a₀,hs,hr⟩ := D.chooseState 0 D.start 1 one_pos
  choose next hn using D.advance
  let a := Nat.rec (motive := State D) a₀ next
  let u (n : ℕ) := (a n).stage
  let r (n : ℕ) := (a n).radius
  let f (n : ℕ) : Curves := D.core (u n)
  have half (n : ℕ) : r (n+1) ≤ r n / 2 := (hn n (a n)).2.2.2.1
  have move (n : ℕ) (x : Circle) : dist (f n x) (f (n+1) x) ≤ r n / 2 :=
    (hn n (a n)).2.2.2.2.1 x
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
    antitone_nat_of_succ_le (fun n => (hn n (a n)).2.2.1)
  refine ⟨u, ⟨K,cont⟩, (cont.isClosedEmbedding inj).isEmbedding,
    hs, fun n => (hn n (a n)).1,
    strictMono_nat_of_lt_succ (fun n => (hn n (a n)).2.1), sub, uniform, ?_⟩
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
    obtain ⟨x,hx⟩ := (hn n (a n)).2.2.2.2.2 y (mem_iInter.mp hy (n+1))
    change dist y (f n x) ≤ r n / 2 at hx
    exact ⟨K x, mem_range_self x, by linarith [tail n x, dist_triangle y (f n x) (K x)]⟩

end Scheme
end WildKnot
