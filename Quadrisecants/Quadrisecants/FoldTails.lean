import Quadrisecants.FoldCover

/-!
# Shortening the two tails without cutting any surviving fold

In §2.6 the two cutoffs may be different. At a fold the cutoff moves to
the endpoint nearer zero, which excludes the whole fold from the open tail.
The residual relation on the shortened domain is then the union of entire
original folds. No surviving pair can use a fold tip or straddle another fold.
-/

namespace Quadrisecants.FoldTails

open Set Quadrisecants.EndsOfPairs Quadrisecants.Matching Quadrisecants.Families
open Quadrisecants.Fold Quadrisecants.Angular Quadrisecants.Obstruction Quadrisecants.Wild

variable {B a b c d l u r : ℝ} {C D : Set (ℝ × ℝ)} {p : ℝ × ℝ}

def tails (a b : ℝ) : Set ℝ := Ioo (-a) 0 ∪ Ioo 0 b

theorem tails_subset (ha : a ≤ c) (hb : b ≤ c) : tails a b ⊆ domain c := by
  rintro t (ht | ht)
  · have h0 : 0 < a := neg_neg_iff_pos.mp (ht.1.trans ht.2)
    exact ⟨⟨(neg_le_neg ha).trans_lt ht.1, ht.2.trans (h0.trans_le ha)⟩, ht.2.ne⟩
  · have h0 : 0 < b := ht.1.trans ht.2
    exact ⟨⟨(neg_lt_zero.mpr (h0.trans_le hb)).trans ht.1, ht.2.trans_le hb⟩, ht.1.ne'⟩

theorem coordinates (hf : IsFold C l u r) (hp : p ∈ C) :
    p.1 ∈ Ico l u ∧ p.2 ∈ Ioc u r :=
  ⟨hf.fst_image ▸ mem_image_of_mem _ hp, hf.snd_image ▸ mem_image_of_mem _ hp⟩

theorem fold_not_compact (hf : IsFold C l u r) : ¬ IsCompact C := by
  intro hk
  have h : (u, u) ∈ closure C := hf.closure_eq.symm ▸ mem_insert _ _
  rw [hk.isClosed.closure_eq] at h
  exact (coordinates hf h).1.2.false

section Intervals

variable {Y : Type*} {h : ℝ → Y}

theorem interval_disjoint (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (hd : D ∈ components h B) (hne : C ≠ D)
    {l' u' r' : ℝ} (hf : IsFold C l u r) (hg : IsFold D l' u' r') :
    Disjoint (Icc l r) (Icc l' r') := by
  apply hf.disjoint hg (component_subset hc) (component_subset hd) _ htwo
  exact disjoint_left.mpr fun _ hx hy => hne (eq_of_common_parameter htwo hc hd
    (.inl (mem_image_of_mem Prod.fst hx)) (.inl (mem_image_of_mem Prod.fst hy)))

/-- A cutoff on the negative side may coincide with the right endpoint.
Equality at the left endpoint would discard only part of the fold. -/
def LeftCut (h : ℝ → Y) (B t : ℝ) : Prop :=
  ∀ C ∈ components h B, ∀ l u r, IsFold C l u r → Icc l r ⊆ domain B → t ∉ Ico l r

def RightCut (h : ℝ → Y) (B t : ℝ) : Prop :=
  ∀ C ∈ components h B, ∀ l u r, IsFold C l u r → Icc l r ⊆ domain B → t ∉ Ioc l r

theorem endpoint_cuts (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (hf : IsFold C l u r) :
    LeftCut h B r ∧ RightCut h B l := by
  have hlr := (hf.left_lt.trans hf.right_lt).le
  constructor
  · intro D hd x y z hg _ hr
    by_cases e : C = D
    · subst D
      exact hr.2.not_ge (coordinates hf hg.base).2.2
    exact (interval_disjoint htwo hc hd e hf hg).notMem_of_mem_left
      (right_mem_Icc.mpr hlr) (Ico_subset_Icc_self hr)
  · intro D hd x y z hg _ hl
    by_cases e : C = D
    · subst D
      exact hl.1.not_ge (coordinates hf hg.base).1.1
    exact (interval_disjoint htwo hc hd e hf hg).notMem_of_mem_left
      (left_mem_Icc.mpr hlr) (Ioc_subset_Icc_self hl)

/-- Start at any inner radius and move inwards only if necessary. -/
theorem left_cut (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) (hd : 0 < d) :
    ∃ a ∈ Ioo 0 d, LeftCut h B (-a) := by
  obtain ⟨t, ht, ht0⟩ := exists_between (neg_lt_zero.mpr hd)
  suffices ∃ x ∈ Ioo (-d) 0, LeftCut h B x by
    obtain ⟨x, hx, hcut⟩ := this
    exact ⟨-x, ⟨neg_pos.mpr hx.2, neg_lt.mp hx.1⟩, by rwa [neg_neg]⟩
  by_cases hcut : LeftCut h B t
  · exact ⟨t, ⟨ht, ht0⟩, hcut⟩
  unfold LeftCut at hcut
  push Not at hcut
  obtain ⟨C, hc, l, u, r, hf, hs, htr⟩ := hcut
  have hr : r < 0 := by
    by_contra! he
    exact (hs (show 0 ∈ Icc l r from ⟨htr.1.trans ht0.le, he⟩)).2 rfl
  exact ⟨r, ⟨ht.trans htr.2, hr⟩, (endpoint_cuts htwo hc hf).1⟩

theorem right_cut (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) (hd : 0 < d) :
    ∃ b ∈ Ioo 0 d, RightCut h B b := by
  obtain ⟨t, ht0, ht⟩ := exists_between hd
  by_cases hcut : RightCut h B t
  · exact ⟨t, ⟨ht0, ht⟩, hcut⟩
  unfold RightCut at hcut
  push Not at hcut
  obtain ⟨C, hc, l, u, r, hf, hs, htl⟩ := hcut
  have hl : 0 < l := by
    by_contra! he
    exact (hs (show 0 ∈ Icc l r from ⟨he, ht0.le.trans htl.2⟩)).2 rfl
  exact ⟨l, ⟨hl, htl.1.trans ht⟩, (endpoint_cuts htwo hc hf).2⟩

/-- A single parameter in the shortened domain brings the entire closed
interval into it, including the previously unused tip and both base ends. -/
theorem whole_interval (ha : 0 < a) (hb : 0 < b)
    (hL : LeftCut h B (-a)) (hR : RightCut h B b)
    (hc : C ∈ components h B) (hf : IsFold C l u r) (hs : Icc l r ⊆ domain B)
    {t : ℝ} (ht : t ∈ Icc l r) (ht' : t ∈ tails a b) : Icc l r ⊆ tails a b := by
  have hlt : -a < t ∧ t < b := by
    rcases ht' with h₁ | h₂
    · exact ⟨h₁.1, h₁.2.trans hb⟩
    · exact ⟨(neg_lt_zero.mpr ha).trans h₂.1, h₂.2⟩
  have hl : -a < l := lt_of_not_ge fun he =>
    hL C hc l u r hf hs ⟨he, hlt.1.trans_le ht.2⟩
  have hr : r < b := lt_of_not_ge fun he =>
    hR C hc l u r hf hs ⟨ht.1.trans_lt hlt.2, he⟩
  intro x hx
  rcases lt_or_gt_of_ne (show x ≠ 0 from (hs hx).2) with hneg | hpos
  · exact .inl ⟨hl.trans_le hx.1, hneg⟩
  · exact .inr ⟨hpos, hx.2.trans_lt hr⟩

/-- No pair from another fold straddles the selected interval. -/
theorem no_straddling (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (hf : IsFold C l u r)
    (hp : p ∈ ⋃₀ FoldCover.folds h B) : p ∈ C ∨ p.2 < l ∨ r < p.1 := by
  obtain ⟨D, ⟨hd, x, y, z, hg⟩, hp⟩ := hp
  by_cases he : C = D
  · exact .inl (he.symm ▸ hp)
  have hdis := interval_disjoint htwo hc hd he hf hg
  obtain ⟨h₁, h₂⟩ := coordinates hg hp
  right
  rcases lt_or_ge z l with hz | hz
  · exact .inl (h₂.2.trans_lt hz)
  right
  have hr : r < x := by
    by_contra! hxr
    have hmax := max_le (hf.left_lt.trans hf.right_lt).le hxr
    exact hdis.notMem_of_mem_left ⟨le_max_left _ _, hmax⟩
      ⟨le_max_right _ _, max_le hz (hg.left_lt.trans hg.right_lt).le⟩
  exact hr.trans_le h₁.1

/-- No fold pair uses the tip of any fold, even as its second parameter. -/
theorem tip_unused (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (hf : IsFold C l u r) :
    u ∉ used (⋃₀ FoldCover.folds h B) := by
  have avoid (q) (hq : q ∈ ⋃₀ FoldCover.folds h B) : q.1 ≠ u ∧ q.2 ≠ u := by
    have hlt : q.1 < q.2 := by
      obtain ⟨D, hd, hm⟩ := hq
      exact (component_subset hd.1 hm).2.1
    rcases no_straddling htwo hc hf hq with hm | h | h
    · exact ⟨(coordinates hf hm).1.2.ne, (coordinates hf hm).2.1.ne'⟩
    · exact ⟨(hlt.trans (h.trans hf.left_lt)).ne, (h.trans hf.left_lt).ne⟩
    · exact ⟨(hf.right_lt.trans h).ne', ((hf.right_lt.trans h).trans hlt).ne'⟩
  rintro (⟨q, hq, he⟩ | ⟨q, hq, he⟩)
  · exact (avoid q hq).1 he
  · exact (avoid q hq).2 he

end Intervals

section Arc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γ η : ℝ → E}

/-- The original components retained in their entirety on the two tails. -/
def whole (γ : ℝ → E) (B a b : ℝ) : Set (Set (ℝ × ℝ)) :=
  {C ∈ components (look γ) B | ∃ l u r, IsFold C l u r ∧ Icc l r ⊆ tails a b}

noncomputable def survivors (γ : ℝ → E) (B c a b : ℝ) : Set (ℝ × ℝ) :=
  (rayPairs γ c \ ⋃₀ compacts γ B) ∩ (tails a b ×ˢ tails a b)

theorem whole_subset : whole γ B a b ⊆ FoldCover.folds (look γ) B := by
  rintro C ⟨hc, l, u, r, hf, _⟩
  exact ⟨hc, l, u, r, hf⟩

theorem whole_schedule (htwo : TwoVisits γ B) :
    ∃ F, FoldCover.IsSchedule (whole γ B a b) F :=
  FoldCover.schedule_of_countable htwo (fun _ hc => hc.1)
    ((FoldCover.folds_countable htwo).mono whole_subset)

theorem whole_survives (htwo : TwoVisits γ B) (ha : a ≤ c) (hb : b ≤ c) :
    ⋃₀ whole γ B a b ⊆ survivors γ B c a b := by
  rintro p ⟨C, ⟨hc, l, u, r, hf, hs⟩, hp⟩
  obtain ⟨h₁, h₂⟩ := coordinates hf hp
  have hm₁ : p.1 ∈ tails a b := hs ⟨h₁.1, (h₁.2.trans hf.right_lt).le⟩
  have hm₂ : p.2 ∈ tails a b := hs ⟨(hf.left_lt.trans h₂.1).le, h₂.2⟩
  have ht := (tails_subset ha hb).trans dom_subset
  have hpair : p ∈ rayPairs γ c :=
    ⟨⟨ht hm₁, ht hm₂⟩, (component_subset hc hp).2⟩
  refine ⟨⟨hpair, ?_⟩, hm₁, hm₂⟩
  rintro ⟨D, ⟨hd, hk⟩, hD⟩
  have he : C = D := eq_of_common_parameter htwo hc hd
    (.inl (mem_image_of_mem Prod.fst hp)) (.inl (mem_image_of_mem Prod.fst hD))
  exact fold_not_compact hf (he.symm ▸ hk)

/-- Once the exceptional components are excluded, the half-open cutoff
conditions suffice to identify all remaining pairs with entire folds. -/
theorem survivors_eq (hh : ContinuousOn (look γ) (domain B)) (htwo : TwoVisits γ B)
    (hd : d < B) (he : ∀ C ∈ exceptional (look γ) B, Disjoint (rayPairs γ d) C)
    (ha : a ∈ Ioo 0 (min c d)) (hb : b ∈ Ioo 0 (min c d))
    (hL : LeftCut (look γ) B (-a)) (hR : RightCut (look γ) B b) :
    survivors γ B c a b = ⋃₀ whole γ B a b := by
  obtain ⟨hac, had⟩ := lt_min_iff.mp ha.2
  obtain ⟨hbc, hbd⟩ := lt_min_iff.mp hb.2
  refine Subset.antisymm ?_ (whole_survives htwo hac.le hbc.le)
  rintro p ⟨⟨hp, hnc⟩, h₁, h₂⟩
  have ht := (tails_subset had.le hbd.le).trans dom_subset
  have hsmall : p ∈ rayPairs γ d := ⟨⟨ht h₁, ht h₂⟩, hp.2⟩
  let C := connectedComponentIn (pairs (look γ) (domain B)) p
  have hpair := small_subset hd hsmall
  have hc : C ∈ components (look γ) B := ⟨p, hpair, rfl⟩
  have hm : p ∈ C := mem_connectedComponentIn hpair
  have hn : ¬ IsCompact C := fun hk => hnc ⟨C, ⟨hc, hk⟩, hm⟩
  have hne : C ∉ exceptional (look γ) B := fun h =>
    (he _ h).notMem_of_mem_left hsmall hm
  obtain ⟨l, u, r, hf, hs, _⟩ := fold_of_nonexceptional hh htwo hc hne hn
  have hfst := (coordinates hf hm).1
  have hx : p.1 ∈ Icc l r := ⟨hfst.1, (hfst.2.trans hf.right_lt).le⟩
  exact ⟨C, ⟨hc, l, u, r, hf, whole_interval ha.1 hb.1 hL hR hc hf hs hx h₁⟩, hm⟩

theorem tip_of_survivors (htwo : TwoVisits γ B)
    (he : survivors γ B c a b = ⋃₀ whole γ B a b)
    (hc : C ∈ whole γ B a b) (hf : IsFold C l u r) :
    u ∉ used (survivors γ B c a b) := by
  rw [he]
  have hs : ⋃₀ whole γ B a b ⊆ ⋃₀ FoldCover.folds (look γ) B := sUnion_mono whole_subset
  exact fun hu => tip_unused htwo hc.1 hf
    (union_subset_union (image_mono hs) (image_mono hs) hu)

/-- This identifies the survivors with the pairs of any current arc whose
coincidences on the outer compact arc are exactly the stipulated residual set. -/
theorem current_pairs (hr : rayPairs η c = rayPairs γ c \ ⋃₀ compacts γ B)
    (ha : a ≤ c) (hb : b ≤ c) :
    pairs (look η) (tails a b) = survivors γ B c a b := by
  have ht := (tails_subset ha hb).trans dom_subset
  rw [survivors, ← hr]
  exact Subset.antisymm
    (fun _ hp => ⟨⟨⟨ht hp.1.1, ht hp.1.2⟩, hp.2⟩, hp.1⟩)
    (fun _ hp => ⟨hp.2, hp.1.2⟩)

theorem interval_subset_tails (hc : C ∈ whole γ B a b) (hf : IsFold C l u r) :
    Icc l r ⊆ tails a b := by
  obtain ⟨_, x, y, z, hg, hs⟩ := hc
  exact (Icc_subset_Icc (coordinates hg hf.base).1.1 (coordinates hg hf.base).2.2).trans hs

/-- After any number of further removals, the remaining coincidences
still satisfy the original fiber bound. -/
theorem current_two_visits (htwo : TwoVisits γ B)
    (he : pairs (look η) (tails a b) ⊆ ⋃₀ whole γ B a b) (v : E) :
    {t ∈ tails a b | look η t = v}.encard ≤ 2 := by
  let A := {t ∈ tails a b | look η t = v}
  rcases le_or_gt A.encard 1 with h | h
  · exact h.trans one_le_two
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.mp h
  have sub : pairs (look η) (tails a b) ⊆ pairs (look γ) (domain B) := by
    intro p hp
    obtain ⟨C, hc, hC⟩ := he hp
    exact component_subset hc.1 hC
  have same (s) (hs : s ∈ A) (t) (ht : t ∈ A) (hne : s ≠ t) :
      t ∈ domain B ∧ look γ t = look γ s := by
    rcases lt_or_gt_of_ne hne with hst | hts
    · have hp := sub (show (s, t) ∈ pairs (look η) (tails a b) from
        ⟨⟨hs.1, ht.1⟩, hst, hs.2.trans ht.2.symm⟩)
      exact ⟨hp.1.2, hp.2.2.symm⟩
    · have hp := sub (show (t, s) ∈ pairs (look η) (tails a b) from
        ⟨⟨ht.1, hs.1⟩, hts, ht.2.trans hs.2.symm⟩)
      exact ⟨hp.1.1, hp.2.2⟩
  refine (encard_mono ?_).trans (htwo (look γ x))
  intro t ht
  by_cases hx' : x = t
  · subst t
    exact ⟨(same y hy x hx hxy.symm).1, rfl⟩
  exact same x hx t ht hx'

/-- An intact fold still gives the same simple arc on the two halves.
The image is taken in the current angular coordinates. -/
theorem current_simple_arc (htwo : TwoVisits γ B)
    (he : pairs (look η) (tails a b) ⊆ ⋃₀ whole γ B a b)
    (hc : C ∈ whole γ B a b) (hf : IsFold C l u r) (keep : C ⊆ pairs (look η) (tails a b)) :
    InjOn (look η) (Icc l u) ∧ InjOn (look η) (Icc u r) ∧
      look η '' Icc l u = look η '' Icc u r :=
  hf.simple_arc keep (interval_subset_tails hc hf ⟨hf.left_lt.le, hf.right_lt.le⟩)
    (current_two_visits htwo he)

/-- Even after other folds have been removed, every pair either belongs
to this fold or lies strictly on one side of the entire interval. -/
theorem current_separation (htwo : TwoVisits γ B)
    (he : pairs (look η) (tails a b) ⊆ ⋃₀ whole γ B a b)
    (hc : C ∈ whole γ B a b) (hf : IsFold C l u r) (hp : p ∈ pairs (look η) (tails a b)) :
    p ∈ C ∨ p.2 < l ∨ r < p.1 :=
  no_straddling htwo hc.1 hf (sUnion_mono whole_subset (he hp))

/-- In the current angular map, the tip has a singleton fiber on the
shortened domain. -/
theorem tip_unique (htwo : TwoVisits γ B)
    (he : pairs (look η) (tails a b) ⊆ ⋃₀ whole γ B a b)
    (hc : C ∈ components (look γ) B) (hf : IsFold C l u r) (hu : u ∈ tails a b)
    {t : ℝ} (ht : t ∈ tails a b) (htip : look η t = look η u) : t = u := by
  have hs : pairs (look η) (tails a b) ⊆ ⋃₀ FoldCover.folds (look γ) B :=
    he.trans (sUnion_mono whole_subset)
  by_contra hne
  apply tip_unused htwo hc hf
  rcases lt_or_gt_of_ne hne with h | h
  · exact .inr ⟨(t, u), hs ⟨⟨ht, hu⟩, h, htip⟩, rfl⟩
  · exact .inl ⟨(u, t), hs ⟨⟨hu, ht⟩, h, htip.symm⟩, rfl⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- For every outer cutoff we may take two strictly smaller open tails.
All surviving pairs on them form exactly the union of the original whole
folds retained there, and no tip participates in any of these pairs. -/
theorem shorten (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B))
    (hi : InjOn γ (Icc (-B) B)) (hw : ¬ FlatAt (γ '' Icc (-B) B) (γ 0))
    (htwo : TwoVisits γ B) (hc' : 0 < c) :
    ∃ a ∈ Ioo 0 c, ∃ b ∈ Ioo 0 c, survivors γ B c a b = ⋃₀ whole γ B a b ∧
      ∀ C ∈ whole γ B a b, ∀ l u r, IsFold C l u r → u ∉ used (survivors γ B c a b) := by
  obtain ⟨d, hd, he⟩ := avoid_finite hB hc hi hw htwo (exceptional_finite htwo)
    (fun _ h => h.1)
  have hmin := lt_min hc' hd.1
  obtain ⟨a, ha, hL⟩ := left_cut htwo hmin
  obtain ⟨b, hb, hR⟩ := right_cut htwo hmin
  have hh : ContinuousOn (look γ) (domain B) :=
    (continuousOn_angular hc hi ⟨neg_nonpos.mpr hB.le, hB.le⟩).mono dom_subset
  have hsur := survivors_eq hh htwo hd.2 he ha hb hL hR
  exact ⟨a, ⟨ha.1, (lt_min_iff.mp ha.2).1⟩, b, ⟨hb.1, (lt_min_iff.mp hb.2).1⟩, hsur,
    fun _ hC _ _ _ hf => tip_of_survivors htwo hsur hC hf⟩

/-- The same shortening after the compact phase, expressed entirely in
terms of the current pairs on the open tails. -/
theorem shorten_current (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B))
    (hi : InjOn γ (Icc (-B) B)) (hw : ¬ FlatAt (γ '' Icc (-B) B) (γ 0))
    (htwo : TwoVisits γ B) (hc' : 0 < c)
    (hr : rayPairs η c = rayPairs γ c \ ⋃₀ compacts γ B) :
    ∃ a ∈ Ioo 0 c, ∃ b ∈ Ioo 0 c, pairs (look η) (tails a b) = ⋃₀ whole γ B a b ∧
      ∀ C ∈ whole γ B a b, ∀ l u r, IsFold C l u r → ∀ t ∈ tails a b,
        look η t = look η u → t = u := by
  obtain ⟨a, ha, b, hb, hsur, _⟩ := shorten hB hc hi hw htwo hc'
  have he := (current_pairs hr ha.2.le hb.2.le).trans hsur
  refine ⟨a, ha, b, hb, he, ?_⟩
  intro C hC l u r hf t ht htip
  have hu := interval_subset_tails hC hf (show u ∈ Icc l r from ⟨hf.left_lt.le, hf.right_lt.le⟩)
  exact tip_unique htwo he.subset hC.1 hf hu ht htip

end Arc

end Quadrisecants.FoldTails
