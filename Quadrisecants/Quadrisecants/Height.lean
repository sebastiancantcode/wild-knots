import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Extending prescribed heights over a compact metric base

A closed partial graph in a cylinder prescribes strictly increasing values on
each vertical fiber and fixes both ends. Compare a point with that graph using
two one-sided distances, with strictly ordered positive weights. Equality of
the weighted distances defines the extended graph. Compactness gives continuity
of the distances and of the resulting height function.
-/

namespace Quadrisecants.Height

open Set

noncomputable section

abbrev Segment (a b : ℝ) := ↥(Icc a b)

variable {X : Type*} [MetricSpace X] {a b : ℝ}

section Penalty

variable {D : Type*} (p : D → X) (s f : D → Segment a b)

/-- Cost of the three simultaneous conditions `p d = x`, `t ≤ s d`, `f d ≤ y`. -/
private def cost (x : X) (t y : Segment a b) (d : D) : ℝ :=
  dist (p d) x + max 0 ((t : ℝ) - s d) + max 0 ((f d : ℝ) - y)

private def gap (x : X) (t y : Segment a b) : ℝ :=
  sInf (cost p s f x t y '' univ)

private def weight (t y : Segment a b) : ℝ :=
  1 + ((t : ℝ) - a) + (b - (y : ℝ))

private def weighted (x : X) (t y : Segment a b) : ℝ :=
  weight t y * gap p s f x t y

private lemma weight_pos (t y : Segment a b) : 0 < weight t y := by
  unfold weight
  linarith only [t.property.1, y.property.2]

private lemma cost_nonneg (x : X) (t y : Segment a b) (d : D) :
    0 ≤ cost p s f x t y d :=
  add_nonneg (add_nonneg dist_nonneg (le_max_left _ _)) (le_max_left _ _)

private lemma cost_mono (x : X) {t y u v : Segment a b}
    (htu : t ≤ u) (hvy : v ≤ y) (d : D) :
    cost p s f x t y d ≤ cost p s f x u v d := by
  exact add_le_add
    (add_le_add le_rfl (max_le_max le_rfl (sub_le_sub htu le_rfl)))
    (max_le_max le_rfl (sub_le_sub le_rfl hvy))

private lemma gap_nonneg [Nonempty D] (x : X) (t y : Segment a b) :
    0 ≤ gap p s f x t y := by
  apply le_csInf (univ_nonempty.image _)
  rintro _ ⟨d, _, rfl⟩
  exact cost_nonneg p s f x t y d

private lemma gap_le (x : X) (t y : Segment a b) (d : D) :
    gap p s f x t y ≤ cost p s f x t y d := by
  apply csInf_le _ (mem_image_of_mem _ (mem_univ d))
  refine ⟨0, ?_⟩
  rintro _ ⟨e, _, rfl⟩
  exact cost_nonneg p s f x t y e

private lemma weighted_zero (x : X) (t y : Segment a b)
    (d : D) (hx : p d = x) (ht : t ≤ s d) (hy : f d ≤ y) :
    weighted p s f x t y = 0 := by
  let : Nonempty D := ⟨d⟩
  have h := gap_le p s f x t y d
  unfold cost at h
  change (t : ℝ) ≤ (s d : ℝ) at ht
  change (f d : ℝ) ≤ (y : ℝ) at hy
  rw [hx, dist_self, max_eq_left (sub_nonpos.mpr ht), max_eq_left (sub_nonpos.mpr hy),
    add_zero, add_zero] at h
  unfold weighted
  rw [le_antisymm h (gap_nonneg p s f x t y), mul_zero]

private lemma weighted_nonneg [Nonempty D] (x : X) (t y : Segment a b) :
    0 ≤ weighted p s f x t y :=
  mul_nonneg (weight_pos t y).le (gap_nonneg p s f x t y)

private lemma gap_mono [Nonempty D] (x : X) {t y u v : Segment a b}
    (htu : t ≤ u) (hvy : v ≤ y) :
    gap p s f x t y ≤ gap p s f x u v := by
  apply le_csInf (univ_nonempty.image _)
  rintro _ ⟨d, _, rfl⟩
  exact (gap_le p s f x t y d).trans (cost_mono p s f x htu hvy d)

private lemma weighted_mono [Nonempty D] (x : X) {t y u v : Segment a b}
    (htu : t ≤ u) (hvy : v ≤ y) :
    weighted p s f x t y ≤ weighted p s f x u v := by
  apply mul_le_mul _ (gap_mono p s f x htu hvy) (gap_nonneg p s f x t y) (weight_pos u v).le
  exact add_le_add (add_le_add le_rfl (sub_le_sub htu le_rfl)) (sub_le_sub le_rfl hvy)

variable [TopologicalSpace D] [CompactSpace D]

private lemma weighted_continuous (hp : Continuous p) (hs : Continuous s)
    (hf : Continuous f) :
    Continuous (fun z : (X × Segment a b) × Segment a b =>
      weighted p s f z.1.1 z.1.2 z.2) := by
  unfold weighted
  apply Continuous.mul (f := fun z : (X × Segment a b) × Segment a b => weight z.1.2 z.2)
  · unfold weight
    fun_prop
  · apply isCompact_univ.continuous_sInf
      (f := fun (z : (X × Segment a b) × Segment a b) d => cost p s f z.1.1 z.1.2 z.2 d)
    change Continuous (fun z : ((X × Segment a b) × Segment a b) × D =>
      cost p s f z.1.1.1 z.1.1.2 z.1.2 z.2)
    unfold cost
    fun_prop

/-- A flat step for the weighted distance in a strictly ordered direction
forces a data point on the specified side of the *far* end of the step. -/
private lemma flat_step [Nonempty D] (hp : Continuous p) (hs : Continuous s)
    (hf : Continuous f) (x : X) {t y u v : Segment a b}
    (htu : t ≤ u) (hvy : v ≤ y) (hne : t < u ∨ v < y)
    (h : weighted p s f x u v ≤ weighted p s f x t y) :
    ∃ d, p d = x ∧ u ≤ s d ∧ f d ≤ v := by
  have hw : weight t y < weight u v := by
    unfold weight
    change (t : ℝ) ≤ (u : ℝ) at htu
    change (v : ℝ) ≤ (y : ℝ) at hvy
    change (t : ℝ) < (u : ℝ) ∨ (v : ℝ) < (y : ℝ) at hne
    rcases hne with htu' | hvy' <;> linarith
  have hz : gap p s f x u v = 0 := by
    refine (gap_nonneg p s f x u v).eq_or_lt.resolve_right ?_ |>.symm
    intro hpos
    exact (not_lt_of_ge h) ((mul_le_mul_of_nonneg_left (gap_mono p s f x htu hvy)
      (weight_pos t y).le).trans_lt (mul_lt_mul_of_pos_right hw hpos))
  have hc : Continuous (cost p s f x u v) := by
    unfold cost
    fun_prop
  obtain ⟨d, _, hd⟩ := (isCompact_univ.image hc).sInf_mem (univ_nonempty.image _)
  have hd0 : cost p s f x u v d = 0 := hd.trans hz
  unfold cost at hd0
  obtain ⟨h₁,h₂⟩ := (add_eq_zero_iff_of_nonneg (add_nonneg dist_nonneg (le_max_left _ _))
    (le_max_left _ _)).mp hd0
  obtain ⟨h₃,h₄⟩ := (add_eq_zero_iff_of_nonneg dist_nonneg (le_max_left _ _)).mp h₁
  exact ⟨d, dist_eq_zero.mp h₃, Subtype.coe_le_coe.mp (sub_nonpos.mp ((le_max_right _ _).trans h₄.le)),
    Subtype.coe_le_coe.mp (sub_nonpos.mp ((le_max_right _ _).trans h₂.le))⟩

end Penalty

section Balance

variable {D : Type*} [TopologicalSpace D] [CompactSpace D]
    {p : D → X} {s f : D → Segment a b}

/-- Swapping the two heights reverses the sign. -/
private def balance (p : D → X) (s f : D → Segment a b)
    (x : X) (t y : Segment a b) : ℝ :=
  weighted p s f x t y - weighted p f s x y t

private lemma balance_continuous (hp : Continuous p) (hs : Continuous s)
    (hf : Continuous f) :
    Continuous (fun z : (X × Segment a b) × Segment a b =>
      balance p s f z.1.1 z.1.2 z.2) := by
  let swap := fun z : (X × Segment a b) × Segment a b => ((z.1.1, z.2), z.1.2)
  have hswap : Continuous swap := by unfold swap; fun_prop
  have hright := (weighted_continuous p f s hp hf hs).comp hswap
  have h := (weighted_continuous p s f hp hs hf).sub hright
  exact h

omit [TopologicalSpace D] [CompactSpace D] in
private lemma balance_zero (d : D) :
    balance p s f (p d) (s d) (f d) = 0 := by
  unfold balance
  rw [weighted_zero p s f _ _ _ d rfl le_rfl le_rfl,
    weighted_zero p f s _ _ _ d rfl le_rfl le_rfl, sub_self]

private lemma exists_root (hp : Continuous p) (hs : Continuous s)
    (hf : Continuous f) (x : X) (t : Segment a b)
    (lo hi : D) (hlo : p lo = x) (hhi : p hi = x)
    (h₁ : s lo ≤ t) (h₂ : t ≤ s hi) :
    ∃ y, balance p s f x t y = 0 := by
  let : PreconnectedSpace (Segment a b) := Subtype.preconnectedSpace isPreconnected_Icc
  let : Nonempty D := ⟨lo⟩
  have hemb : Continuous (fun y : Segment a b => ((x,t),y)) := by fun_prop
  have hc := (balance_continuous hp hs hf).comp hemb
  change Continuous (balance p s f x t) at hc
  apply intermediate_value_univ (f hi) (f lo) hc
  constructor
  · unfold balance
    rw [weighted_zero p s f _ _ _ hi hhi h₂ le_rfl]
    exact sub_nonpos.mpr (weighted_nonneg p f s _ _ _)
  · unfold balance
    rw [weighted_zero p f s _ _ _ lo hlo le_rfl h₁]
    exact sub_nonneg.mpr (weighted_nonneg p s f _ _ _)

end Balance

section Graph

variable {E : Set (X × Segment a b)} {f : E → Segment a b}

private def base (d : E) : X := d.1.1
private def ht (d : E) : Segment a b := d.1.2

private lemma base_cont : Continuous (base (E := E)) :=
  continuous_subtype_val.fst

private lemma ht_cont : Continuous (ht (E := E)) :=
  continuous_subtype_val.snd

/-- Strict increase is required only between prescribed points in one fiber. -/
def FiberwiseStrictMono (f : E → Segment a b) : Prop :=
  ∀ d e : E, d.1.1 = e.1.1 → d.1.2 < e.1.2 → f d < f e

/-- Along an increase in input and a decrease in output, the first term
of `balance` increases weakly and the second decreases weakly. Two distinct
zeros would force both terms to be constant. Applying `flat_step` in each
direction would then contradict the prescribed order in this fiber. -/
private lemma no_crossing [CompactSpace E] [Nonempty E]
    (hf : Continuous f) (hm : FiberwiseStrictMono f) {x : X}
    {t y u v : Segment a b}
    (h : balance base ht f x t y = 0) (h' : balance base ht f x u v = 0)
    (htu : t ≤ u) (hvy : v ≤ y) (hne : t < u ∨ v < y) : False := by
  have e₁ := sub_eq_zero.mp h
  have e₂ := sub_eq_zero.mp h'
  obtain ⟨d, hd, hud, hdv⟩ := flat_step base ht f base_cont ht_cont hf x htu hvy hne
    (e₂.le.trans ((weighted_mono base f ht x hvy htu).trans e₁.ge))
  obtain ⟨e, he, hye, het⟩ := flat_step base f ht base_cont hf ht_cont x hvy htu hne.symm
    (e₁.ge.trans ((weighted_mono base ht f x htu hvy).trans e₂.le))
  have hbase : base e = base d := he.trans hd.symm
  have hl : ht e ≤ ht d := (het.trans htu).trans hud
  have hr : f d ≤ f e := (hdv.trans hvy).trans hye
  rcases hl.eq_or_lt with hsame | hlt
  · have : e = d := Subtype.ext (Prod.ext hbase hsame)
    subst e
    rcases hne with htu' | hvy'
    · exact (not_lt_of_ge (hud.trans het)) htu'
    · exact (not_lt_of_ge (hye.trans hdv)) hvy'
  · exact (not_lt_of_ge hr) (hm e d hbase hlt)

private lemma root_unique [CompactSpace E] [Nonempty E]
    (hf : Continuous f) (hm : FiberwiseStrictMono f) {x : X}
    {t y v : Segment a b}
    (h : balance base ht f x t y = 0) (h' : balance base ht f x t v = 0) :
    y = v := by
  rcases lt_trichotomy y v with hlt | heq | hgt
  · exact (no_crossing hf hm h' h le_rfl hlt.le (.inr hlt)).elim
  · exact heq
  · exact (no_crossing hf hm h h' le_rfl hgt.le (.inr hgt)).elim

/-- The height of the lower end. -/
def lower (h : a ≤ b) : Segment a b := ⟨a, le_rfl, h⟩

/-- The height of the upper end. -/
def upper (h : a ≤ b) : Segment a b := ⟨b, h, le_rfl⟩

/-- Extension over the full cylinder, fixing its base and strictly increasing on
each fiber. In particular, the choices `a = 0`, `b = R` and `a = -1`, `b = 1`
cover radial and chart heights respectively. -/
theorem height_extension [CompactSpace X] (hab : a ≤ b) (hE : IsClosed E)
    (hf : Continuous f) (hm : FiberwiseStrictMono f)
    (hlo : ∀ x : X, (x, lower hab) ∈ E)
    (hhi : ∀ x : X, (x, upper hab) ∈ E)
    (hfixlo : ∀ x : X, f ⟨_, hlo x⟩ = lower hab)
    (hfixhi : ∀ x : X, f ⟨_, hhi x⟩ = upper hab) :
    ∃ H : (X × Segment a b) ≃ₜ (X × Segment a b),
      (∀ z, (H z).1 = z.1) ∧
      (∀ x : X, StrictMono (fun t => (H (x,t)).2)) ∧
      (∀ d : E, H d.1 = (d.1.1, f d)) := by
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE.isCompact
  have ex (z : X × Segment a b) :
      ∃ y, balance base ht f z.1 z.2 y = 0 :=
    exists_root base_cont ht_cont hf z.1 z.2 ⟨_,hlo z.1⟩ ⟨_,hhi z.1⟩
      rfl rfl z.2.property.1 z.2.property.2
  let g : X × Segment a b → Segment a b := fun z => (ex z).choose
  have hg (z : X × Segment a b) :
      balance base ht f z.1 z.2 (g z) = 0 := (ex z).choose_spec
  -- Uniqueness identifies the graph with a closed zero set.
  have hc : Continuous g := by
    apply continuous_of_isClosed_graph
    have heq : Function.graph g =
        {z : (X × Segment a b) × Segment a b |
          balance base ht f z.1.1 z.1.2 z.2 = 0} := by
      apply Set.ext
      rintro ⟨z,y⟩
      let : Nonempty E := ⟨⟨_,hlo z.1⟩⟩
      change g z = y ↔ balance base ht f z.1 z.2 y = 0
      exact ⟨fun e => e ▸ hg z, root_unique hf hm (hg z)⟩
    rw [heq]
    exact isClosed_eq (balance_continuous base_cont ht_cont hf) continuous_const
  have hmono (x : X) : StrictMono (fun t => g (x,t)) := by
    let : Nonempty E := ⟨⟨_,hlo x⟩⟩
    intro t u htu
    exact lt_of_not_ge (fun h => no_crossing hf hm (hg (x,t)) (hg (x,u))
      htu.le h (.inl htu))
  let F : X × Segment a b → X × Segment a b := fun z => (z.1,g z)
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨x,t⟩ ⟨x',u⟩ he
      have hx : x = x' := congrArg Prod.fst he
      subst x'
      exact Prod.ext rfl ((hmono x).injective (congrArg Prod.snd he))
    · -- Interchange input and output to obtain a preimage at every height.
      rintro ⟨x,y⟩
      let : Nonempty E := ⟨⟨_,hlo x⟩⟩
      have hlo' : f ⟨_,hlo x⟩ ≤ y := by rw [hfixlo]; exact y.property.1
      have hhi' : y ≤ f ⟨_,hhi x⟩ := by rw [hfixhi]; exact y.property.2
      obtain ⟨t,h⟩ := exists_root base_cont hf ht_cont x y ⟨_,hlo x⟩ ⟨_,hhi x⟩
        rfl rfl hlo' hhi'
      have ht' : balance base ht f x t y = 0 := sub_eq_zero.mpr (sub_eq_zero.mp h).symm
      exact ⟨(x,t), Prod.ext rfl (root_unique hf hm (hg (x,t)) ht')⟩
  let e := Equiv.ofBijective F hbij
  have he : Continuous (e : X × Segment a b → X × Segment a b) := continuous_fst.prodMk hc
  refine ⟨Continuous.homeoOfEquivCompactToT2 he, fun _ => rfl, hmono, ?_⟩
  intro d
  let : Nonempty E := ⟨d⟩
  exact Prod.ext rfl (root_unique hf hm (hg d.1) (balance_zero d))

end Graph
end
end Quadrisecants.Height

