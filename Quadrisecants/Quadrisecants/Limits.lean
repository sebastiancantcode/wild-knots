import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith

/-!
# Limits of successive angular changes

We work on a complete metric ambient space and allow the parameter space
to be noncompact.  At each stage a compact family of pairs records gaps
seen at any earlier stage.  A decreasing bound on consecutive displacements
reserves enough of every such gap to survive passage to the limit.
-/

namespace Quadrisecants.Limits

open Filter Set
open scoped Topology

variable {X Y T : Type*} [MetricSpace X] [MetricSpace Y]

section Convergence

variable {b : ℕ → ℝ}

/-- A bound that halves at each step controls every shifted sequence. -/
theorem halving_bound (hb : ∀ n, b (n + 1) ≤ b n / 2) (n k : ℕ) :
    b (k + n) ≤ b n / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add, pow_succ, ← div_div]
    exact (hb (k + n)).trans (div_le_div_of_nonneg_right ih (by norm_num))

/-- The geometric tail starting at any stage costs at most twice the
first displacement bound. The domain has no compactness requirement. -/
theorem uniform_limit [CompleteSpace Y] (h : ℕ → T → Y)
    (hb : ∀ n, b (n + 1) ≤ b n / 2)
    (hm : ∀ n t, dist (h n t) (h (n + 1) t) ≤ b n) :
    ∃ f : T → Y, TendstoUniformly h f atTop ∧
      ∀ n t, dist (h n t) (f t) ≤ 2 * b n := by
  have hgeo (t : T) (n k : ℕ) :
      dist (h (k + n) t) (h (k + 1 + n) t) ≤ 2 * b n / 2 / 2 ^ k := by
    rw [show 2 * b n / 2 = b n by linarith, Nat.succ_add]
    exact (hm (k + n) t).trans (halving_bound hb n k)
  have hcauchy (t : T) : CauchySeq (fun n => h n t) :=
    cauchySeq_of_le_geometric_two (C := 2 * b 0) (fun k => hgeo t 0 k)
  choose f hf using fun t => cauchySeq_tendsto_of_complete (hcauchy t)
  have htail (n : ℕ) (t : T) : dist (h n t) (f t) ≤ 2 * b n := by
    have ht := (hf t).comp (tendsto_add_atTop_nat n)
    simpa using dist_le_of_le_geometric_two_of_tendsto₀ (hgeo t n) ht
  refine ⟨f, Metric.tendstoUniformly_iff.mpr ?_, htail⟩
  intro ε hε
  have hlim : Tendsto (fun k : ℕ => (2 * b 0) / 2 ^ k) atTop (𝓝 0) := by
    simpa only [show 2 * (2 * b 0) / 2 = 2 * b 0 by linarith] using
      (summable_geometric_two' (2 * (2 * b 0))).tendsto_atTop_zero
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn t
  rw [dist_comm]
  apply (htail n t).trans_lt
  rw [mul_div_assoc] at hn
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (halving_bound hb 0 n) (by norm_num)) hn

/-- A uniform limit of homeomorphisms is a homeomorphism when their
inverses also converge uniformly. -/
theorem homeomorph_of_limits (H : ℕ → X ≃ₜ X) {f g : X → X}
    (hf : TendstoUniformly (fun n x => H n x) f atTop)
    (hg : TendstoUniformly (fun n x => (H n).symm x) g atTop) :
    ∃ e : X ≃ₜ X, (⇑e) = f ∧ (⇑e.symm) = g := by
  have cf := hf.continuous (Eventually.of_forall fun n => (H n).continuous).frequently
  have cg := hg.continuous (Eventually.of_forall fun n => (H n).symm.continuous).frequently
  have left (x : X) : g (f x) = x := by
    apply tendsto_nhds_unique (hg.tendsto_comp cg.continuousAt (hf.tendsto_at x))
    simp
  have right (x : X) : f (g x) = x := by
    apply tendsto_nhds_unique (hf.tendsto_comp cf.continuousAt (hg.tendsto_at x))
    simp
  exact ⟨⟨⟨f, g, left, right⟩, cf, cg⟩, rfl, rfl⟩

/-- Uniform continuity of the current inverse gives a forward tolerance
sufficient for the inverse displacement estimate. -/
theorem inverse_tolerance_of_uniform (e : X ≃ₜ X) (hu : UniformContinuous e.symm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : X ≃ₜ X, (∀ x, dist (e x) (d x) ≤ δ) →
      ∀ x, dist (e.symm x) (d.symm x) ≤ ε := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuous_iff.mp
    hu ε hε
  refine ⟨δ / 2, half_pos hδ, fun d hd x => ?_⟩
  have h := (hd (d.symm x)).trans_lt (half_lt_self hδ)
  rw [d.apply_symm_apply, dist_comm] at h
  simpa using (hsmall h).le

theorem inverse_tolerance [CompactSpace X] (e : X ≃ₜ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ d : X ≃ₜ X, (∀ x, dist (e x) (d x) ≤ δ) →
      ∀ x, dist (e.symm x) (d.symm x) ≤ ε := by
  exact inverse_tolerance_of_uniform e
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) hε

/-- Joint uniform convergence for geometrically bounded maps and inverses. -/
theorem homeomorph_limit [CompleteSpace X] (H : ℕ → X ≃ₜ X)
    (hb : ∀ n, b (n + 1) ≤ b n / 2)
    (hH : ∀ n x, dist (H n x) (H (n + 1) x) ≤ b n)
    (hi : ∀ n x, dist ((H n).symm x) ((H (n + 1)).symm x) ≤ b n) :
    ∃ e : X ≃ₜ X, TendstoUniformly (fun n x => H n x) e atTop ∧
      TendstoUniformly (fun n x => (H n).symm x) e.symm atTop := by
  obtain ⟨f, hf, _⟩ := uniform_limit (fun n x => H n x) hb hH
  obtain ⟨g, hg, _⟩ := uniform_limit (fun n x => (H n).symm x) hb hi
  obtain ⟨e, he, hei⟩ := homeomorph_of_limits H hf hg
  exact ⟨e, he.symm ▸ hf, hei.symm ▸ hg⟩

end Convergence

section Angular

variable (K : ℕ → Set T) (h : ℕ → T → Y)

/-- On the compact square at stage `n`, register every pair whose
gap at *some* stage up to `n` was at least `1/(n+1)`. -/
def protectedPairs (n : ℕ) : Set (T × T) :=
  ⋃ j : Fin (n + 1), (K n ×ˢ K n) ∩
    {p | 1 / ((n : ℝ) + 1) ≤ dist (h j p.1) (h j p.2)}

theorem protectedPairs_compact [TopologicalSpace T] (n : ℕ)
    (hK : IsCompact (K n)) (hc : ∀ i ≤ n, Continuous (h i)) :
    IsCompact (protectedPairs K h n) := by
  apply isCompact_iUnion
  intro i
  have hi := hc i (Nat.le_of_lt_succ i.isLt)
  exact (hK.prod hK).inter_right (isClosed_le continuous_const
    ((hi.comp continuous_fst).dist (hi.comp continuous_snd)))

/-- Compactness yields one positive separation for all registered pairs.
This includes the case of an empty registration set. -/
theorem positive_gap [TopologicalSpace T] (n : ℕ)
    (hK : IsCompact (K n)) (hc : ∀ i ≤ n, Continuous (h i))
    (hs : ∀ i ≤ n, ∀ s t, h i s ≠ h i t → h n s ≠ h n t) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ protectedPairs K h n, d ≤ dist (h n p.1) (h n p.2) := by
  have hcont := hc n le_rfl
  apply (protectedPairs_compact K h n hK hc).exists_forall_le'
    ((hcont.comp continuous_fst).dist (hcont.comp continuous_snd)).continuousOn
  intro p hp
  obtain ⟨j, _, hj⟩ := Set.mem_iUnion.mp hp
  exact dist_pos.mpr (hs j (Nat.le_of_lt_succ j.isLt) p.1 p.2
    (dist_pos.mp (lt_of_lt_of_le (by positivity : 0 < 1 / ((n : ℝ) + 1)) hj)))

/-- Every pair that was ever distinct is registered at a finite stage. -/
theorem eventually_protected (hK : ∀ t, ∀ᶠ n in atTop, t ∈ K n)
    {s t : T} {j : ℕ} (hj : h j s ≠ h j t) :
    ∀ᶠ n in atTop, (s, t) ∈ protectedPairs K h n := by
  have hm := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds (dist_pos.mpr hj))
  filter_upwards [hK s, hK t, eventually_ge_atTop j, hm] with n hs ht hn hgap
  exact Set.mem_iUnion.mpr ⟨⟨j, Nat.lt_succ_of_le hn⟩, ⟨hs, ht⟩, hgap.le⟩

/-- The limiting angular coincidence relation is exactly the intersection
of the finite-stage relations. The displacement allowance at each stage
is at most one eighth of the current separation of every registered pair. -/
theorem angular_limit [TopologicalSpace T] [CompleteSpace Y]
    (hK : ∀ t, ∀ᶠ n in atTop, t ∈ K n) (hc : ∀ i, Continuous (h i))
    {b : ℕ → ℝ} (hpos : ∀ n, 0 < b n) (hb : ∀ n, b (n + 1) ≤ b n / 2)
    (hm : ∀ n t, dist (h n t) (h (n + 1) t) ≤ b n)
    (hgap : ∀ n, ∀ p ∈ protectedPairs K h n, 8 * b n ≤ dist (h n p.1) (h n p.2)) :
    ∃ f : T → Y, Continuous f ∧ TendstoUniformly h f atTop ∧
      ∀ s t, f s = f t ↔ ∀ n, h n s = h n t := by
  obtain ⟨f, hf, htail⟩ := uniform_limit h hb hm
  refine ⟨f, hf.continuous (Eventually.of_forall hc).frequently, hf, fun s t => ⟨?_, ?_⟩⟩
  · intro he j
    by_contra hj
    obtain ⟨n, hn⟩ := (eventually_protected K h hK hj).exists
    have hbound : dist (h n s) (h n t) ≤ 2 * b n + 2 * b n := by
      apply (dist_triangle _ (f s) _).trans
      refine add_le_add (htail n s) ?_
      rw [he, dist_comm]
      exact htail n t
    have hlow : 8 * b n ≤ dist (h n s) (h n t) := hgap n (s, t) hn
    linarith [hpos n]
  · intro he
    exact tendsto_nhds_unique ((hf.tendsto_at s).congr he)
      (hf.tendsto_at t)

end Angular

/-- A step may inspect the whole finite history.  Only extendible
histories have to supply a next choice. -/
private theorem exists_history {Z : Type*} (z₀ : Z)
    (valid : ℕ → (ℕ → Z) → Prop) (R : ℕ → (ℕ → Z) → Z → Prop)
    (init : ∀ s, s 0 = z₀ → valid 0 s)
    (advance : ∀ n s, valid n s → R n s (s (n + 1)) → valid (n + 1) s)
    (step : ∀ n s, valid n s → ∃ z, R n s z)
    (localR : ∀ n s t z, (∀ i ≤ n, t i = s i) → R n s z → R n t z) :
    ∃ s, s 0 = z₀ ∧ ∀ n, valid n s ∧ R n s (s (n + 1)) := by
  classical
  have total (n : ℕ) (s : ℕ → Z) :
      ∃ z, ∀ t, (∀ i ≤ n, t i = s i) → valid n t → R n t z := by
    by_cases ok : ∃ t, (∀ i ≤ n, t i = s i) ∧ valid n t
    · obtain ⟨t, ht, hv⟩ := ok
      obtain ⟨z, hz⟩ := step n t hv
      refine ⟨z, fun u hu _ => localR n t u z ?_ hz⟩
      exact fun i hi => (hu i hi).trans (ht i hi).symm
    · exact ⟨z₀, fun t ht hv => (ok ⟨t, ht, hv⟩).elim⟩
  choose next hnext using total
  let F : ℕ → ℕ → Z := Nat.rec (fun _ => z₀)
    (fun n s => Function.update s (n + 1) (next n s))
  have succ (n : ℕ) : F (n + 1) = Function.update (F n) (n + 1) (next n (F n)) := rfl
  let s : ℕ → Z := fun n => F n n
  have agree (n i : ℕ) (hi : i ≤ n) : s i = F n i := by
    induction n, hi using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [succ, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le hn))]
      exact ih
  have progress (n : ℕ) (hv : valid n s) : R n s (s (n + 1)) := by
    have hs : s (n + 1) = next n (F n) := by
      change F (n + 1) (n + 1) = _
      rw [succ, Function.update_self]
    rw [hs]
    exact hnext n (F n) s (agree n) hv
  have inv (n : ℕ) : valid n s := by
    induction n with
    | zero => exact init s rfl
    | succ n ih => exact advance n s ih (progress n ih)
  exact ⟨s, rfl, fun n => ⟨inv n, progress n (inv n)⟩⟩

section Construction

variable {S : Type*} [TopologicalSpace T] [CompleteSpace Y]

variable (K : ℕ → Set T) (A : S → T → Y) (H : S → X ≃ₜ X)
  (Good : ℕ → S → Prop) (R : ℕ → S → S → Prop)

private structure Valid (n : ℕ) (s : ℕ → S × ℝ) : Prop where
  good : Good n (s n).1
  pos : 0 < (s n).2
  cont : ∀ i ≤ n, Continuous (A (s i).1)
  stable : ∀ i ≤ n, ∀ u v, A (s i).1 u ≠ A (s i).1 v → A (s n).1 u ≠ A (s n).1 v

private structure Chosen (n : ℕ) (s : ℕ → S × ℝ) (z : S × ℝ) : Prop where
  good : Good (n + 1) z.1
  made : R n (s n).1 z.1
  pos : 0 < z.2
  half : z.2 ≤ (s n).2 / 2
  stable : ∀ u v, A (s n).1 u ≠ A (s n).1 v → A z.1 u ≠ A z.1 v
  angle : ∀ u, dist (A (s n).1 u) (A z.1 u) ≤ z.2
  forward : ∀ x, dist (H (s n).1 x) (H z.1 x) ≤ z.2
  inverse : ∀ x, dist ((H (s n).1).symm x) ((H z.1).symm x) ≤ z.2
  gap : ∀ p ∈ protectedPairs K (fun i => A (s i).1) n,
    8 * z.2 ≤ dist (A (s n).1 p.1) (A (s n).1 p.2)

/-- The infinite construction in §2.5.  A state can carry the chart
and contact bookkeeping as well as the two maps. `Good` gives the
stage invariant, and `R` specifies the required modification.

It suffices to realize each prescribed step at an arbitrarily small
positive scale in forward ambient and angular displacement while retaining
all distinctions. We choose the scales, including inverse control, and
obtain a limiting ambient homeomorphism and the exact angular fibers. -/
theorem infinite_composition_complete [CompleteSpace X] (s₀ : S) (h₀ : Good 0 s₀)
    (hK : ∀ n, IsCompact (K n)) (hexh : ∀ t, ∀ᶠ n in atTop, t ∈ K n)
    (hc : ∀ n s, Good n s → Continuous (A s))
    (uc : ∀ n s, Good n s → UniformContinuous (H s).symm)
    (hstep : ∀ n s, Good n s → ∀ ε : ℝ, 0 < ε → ∃ z,
      Good (n + 1) z ∧ R n s z ∧
      (∀ u v, A s u ≠ A s v → A z u ≠ A z v) ∧
      (∀ u, dist (A s u) (A z u) ≤ ε) ∧ (∀ x, dist (H s x) (H z x) ≤ ε)) :
    ∃ (s : ℕ → S) (e : X ≃ₜ X) (f : T → Y),
      s 0 = s₀ ∧ (∀ n, Good n (s n) ∧ R n (s n) (s (n + 1))) ∧
      TendstoUniformly (fun n x => H (s n) x) e atTop ∧
      TendstoUniformly (fun n x => (H (s n)).symm x) e.symm atTop ∧
      Continuous f ∧ TendstoUniformly (fun n => A (s n)) f atTop ∧
      ∀ u v, f u = f v ↔ ∀ n, A (s n) u = A (s n) v := by
  have init (s : ℕ → S × ℝ) (hs : s 0 = (s₀, 1)) : Valid A Good 0 s := by
    refine ⟨by rw [hs]; exact h₀, by rw [hs]; exact one_pos, ?_, ?_⟩
    · intro i hi
      rw [Nat.eq_zero_of_le_zero hi, hs]
      exact hc 0 s₀ h₀
    · intro i hi
      rw [Nat.eq_zero_of_le_zero hi]
      exact fun _ _ => id
  have advance (n : ℕ) (s : ℕ → S × ℝ) (hv : Valid A Good n s)
      (hn : Chosen K A H Good R n s (s (n + 1))) : Valid A Good (n + 1) s := by
    refine ⟨hn.good, hn.pos, ?_, ?_⟩
    · intro i hi
      rcases hi.eq_or_lt with rfl | hlt
      · exact hc _ _ hn.good
      · exact hv.cont i (Nat.le_of_lt_succ hlt)
    · intro i hi u v huv
      rcases hi.eq_or_lt with rfl | hlt
      · exact huv
      · exact hn.stable u v (hv.stable i (Nat.le_of_lt_succ hlt) u v huv)
  have step (n : ℕ) (s : ℕ → S × ℝ) (hv : Valid A Good n s) :
      ∃ z, Chosen K A H Good R n s z := by
    obtain ⟨d, hd, hgap⟩ := positive_gap K (fun i => A (s i).1) n (hK n) hv.cont hv.stable
    let b := min ((s n).2 / 2) (d / 8)
    have hb : 0 < b := lt_min (half_pos hv.pos) (by positivity)
    obtain ⟨δ, hδ, hsmall⟩ := inverse_tolerance_of_uniform (H (s n).1) (uc n _ hv.good) hb
    obtain ⟨z, good, made, stable, angular, forward⟩ :=
      hstep n (s n).1 hv.good (min b δ) (lt_min hb hδ)
    refine ⟨(z, b), good, made, hb, min_le_left _ _, stable,
      fun u => (angular u).trans (min_le_left _ _),
      fun x => (forward x).trans (min_le_left _ _),
      hsmall (H z) (fun x => (forward x).trans (min_le_right _ _)), ?_⟩
    intro p hp
    have hbd : b ≤ d / 8 := min_le_right _ _
    exact le_trans (show 8 * b ≤ d by linarith) (hgap p hp)
  have localR (n : ℕ) (s t : ℕ → S × ℝ) (z : S × ℝ)
      (he : ∀ i ≤ n, t i = s i) (hz : Chosen K A H Good R n s z) :
      Chosen K A H Good R n t z := by
    have ht := he n le_rfl
    refine ⟨hz.good, ht.symm ▸ hz.made, hz.pos, ht.symm ▸ hz.half, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ht]; exact hz.stable
    · rw [ht]; exact hz.angle
    · rw [ht]; exact hz.forward
    · rw [ht]; exact hz.inverse
    · intro p hp
      rw [ht]
      apply hz.gap p
      obtain ⟨j, hmem, hdist⟩ := mem_iUnion.mp hp
      refine mem_iUnion.mpr ⟨j, hmem, ?_⟩
      simpa only [Set.mem_ofPred_eq, he j (Nat.le_of_lt_succ j.isLt)] using hdist
  obtain ⟨s, hs, hrun⟩ := exists_history (s₀, 1) (Valid A Good)
    (Chosen K A H Good R) init advance step localR
  let b := fun n => (s (n + 1)).2
  have hb (n : ℕ) : b (n + 1) ≤ b n / 2 := (hrun (n + 1)).2.half
  obtain ⟨e, he, hi⟩ := homeomorph_limit (fun n => H (s n).1) hb
    (fun n => (hrun n).2.forward) (fun n => (hrun n).2.inverse)
  obtain ⟨f, hf, hu, heq⟩ := angular_limit K (fun n => A (s n).1) hexh
    (fun n => (hrun n).1.cont n le_rfl) (fun n => (hrun n).2.pos) hb
    (fun n => (hrun n).2.angle) (fun n => (hrun n).2.gap)
  exact ⟨fun n => (s n).1, e, f, congrArg Prod.fst hs,
    fun n => ⟨(hrun n).1.good, (hrun n).2.made⟩, he, hi, hf, hu, heq⟩

theorem infinite_composition [CompactSpace X] (s₀ : S) (h₀ : Good 0 s₀)
    (hK : ∀ n, IsCompact (K n)) (hexh : ∀ t, ∀ᶠ n in atTop, t ∈ K n)
    (hc : ∀ n s, Good n s → Continuous (A s))
    (hstep : ∀ n s, Good n s → ∀ ε : ℝ, 0 < ε → ∃ z,
      Good (n + 1) z ∧ R n s z ∧
      (∀ u v, A s u ≠ A s v → A z u ≠ A z v) ∧
      (∀ u, dist (A s u) (A z u) ≤ ε) ∧ (∀ x, dist (H s x) (H z x) ≤ ε)) :
    ∃ (s : ℕ → S) (e : X ≃ₜ X) (f : T → Y),
      s 0 = s₀ ∧ (∀ n, Good n (s n) ∧ R n (s n) (s (n + 1))) ∧
      TendstoUniformly (fun n x => H (s n) x) e atTop ∧
      TendstoUniformly (fun n x => (H (s n)).symm x) e.symm atTop ∧
      Continuous f ∧ TendstoUniformly (fun n => A (s n)) f atTop ∧
      ∀ u v, f u = f v ↔ ∀ n, A (s n) u = A (s n) v := by
  exact infinite_composition_complete K A H Good R s₀ h₀ hK hexh hc
    (fun _ s _ => CompactSpace.uniformContinuous_of_continuous (H s).symm.continuous) hstep

end Construction

/-- Agreement with the ambient realization on the tracked subarc passes to
the limit. Here `realize t` inserts the direction at its prescribed radius.
No hypothesis on the remaining parameter values is needed. -/
theorem agreement {H : ℕ → X ≃ₜ X} {h : ℕ → T → Y}
    {e : X ≃ₜ X} {f : T → Y}
    (hH : TendstoUniformly (fun n x => H n x) e atTop)
    (hf : TendstoUniformly h f atTop) (k : T → X) (realize : T → Y → X) (U : Set T)
    (hc : ∀ t ∈ U, Continuous (realize t))
    (ha : ∀ n, ∀ t ∈ U, H n (k t) = realize t (h n t)) :
    ∀ t ∈ U, e (k t) = realize t (f t) := by
  intro t ht
  have hlim := ((hc t ht).tendsto (f t)).comp (hf.tendsto_at t)
  exact tendsto_nhds_unique ((hH.tendsto_at (k t)).congr fun n => ha n t ht) hlim

end Quadrisecants.Limits



