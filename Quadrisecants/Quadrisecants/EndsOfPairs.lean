import Quadrisecants.Fold

/-!
# Components approaching the ends of a punctured interval

For §2.6 there are four one-sided ends of the parameter domain. A projection
interval accumulating at one of these ends contains a whole interval next to
it. Two components using the same parameter must coincide, even if they use
it in different coordinate positions. This bounds the number of exceptional
components by four.
-/

namespace Quadrisecants.EndsOfPairs

open Set Quadrisecants.Matching

variable {Y : Type*} {h : ℝ → Y} {B : ℝ} {C D : Set (ℝ × ℝ)}

def domain (B : ℝ) : Set ℝ := Ioo (-B) B \ {0}

def components (h : ℝ → Y) (B : ℝ) : Set (Set (ℝ × ℝ)) :=
  {C | ∃ p ∈ pairs h (domain B), C = connectedComponentIn (pairs h (domain B)) p}

def exceptional (h : ℝ → Y) (B : ℝ) : Set (Set (ℝ × ℝ)) :=
  {C ∈ components h B | ¬ closure (Prod.fst '' C) ⊆ domain B ∨
    ¬ closure (Prod.snd '' C) ⊆ domain B}

/-- Parameters used in either coordinate of a pair in a component. -/
def used (C : Set (ℝ × ℝ)) : Set ℝ := Prod.fst '' C ∪ Prod.snd '' C

def fromRight (h : ℝ → Y) (B x : ℝ) : Set (Set (ℝ × ℝ)) :=
  {C ∈ components h B | ∃ y > x, Ioo x y ⊆ used C}

def fromLeft (h : ℝ → Y) (B x : ℝ) : Set (Set (ℝ × ℝ)) :=
  {C ∈ components h B | ∃ y < x, Ioo y x ⊆ used C}

theorem component_subset (hc : C ∈ components h B) : C ⊆ pairs h (domain B) := by
  obtain ⟨p, _, rfl⟩ := hc
  exact connectedComponentIn_subset _ _

theorem component_connected (hc : C ∈ components h B) : IsConnected C := by
  obtain ⟨p, hp, rfl⟩ := hc
  exact isConnected_connectedComponentIn_iff.mpr hp

theorem used_subset (hc : C ∈ components h B) : used C ⊆ domain B := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · exact (component_subset hc hx).1.1
  · exact (component_subset hc hx).1.2

theorem eq_of_common_parameter (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (hd : D ∈ components h B)
    {x : ℝ} (hx : x ∈ used C) (hy : x ∈ used D) : C = D := by
  have hs := component_subset hc
  have ht := component_subset hd
  have he {p q : ℝ × ℝ} (hp : p ∈ C) (hq : q ∈ D) (heq : p = q) : C = D := by
    obtain ⟨z, _, rfl⟩ := hc
    obtain ⟨w, _, rfl⟩ := hd
    subst q
    exact (connectedComponentIn_eq hp).trans (connectedComponentIn_eq hq).symm
  obtain ⟨hi, hj, hdis⟩ := pair_projections htwo (Subset.rfl : pairs h (domain B) ⊆ _)
  rcases hx with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    rcases hy with ⟨q, hq, heq⟩ | ⟨q, hq, heq⟩
  · exact he hp hq (hi (hs hp) (ht hq) heq.symm)
  · exact (hdis.notMem_of_mem_left (mem_image_of_mem _ (hs hp)) ⟨q, ht hq, heq⟩).elim
  · exact (hdis.notMem_of_mem_right (mem_image_of_mem _ (hs hp)) ⟨q, ht hq, heq⟩).elim
  · exact he hp hq (hj (hs hp) (ht hq) heq.symm)

theorem fromRight_subsingleton (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) (x : ℝ) :
    (fromRight h B x).Subsingleton := by
  rintro C ⟨hc, y, hxy, hy⟩ D ⟨hd, z, hxz, hz⟩
  obtain ⟨t, hxt, ht⟩ := exists_between (lt_min hxy hxz)
  exact eq_of_common_parameter htwo hc hd (hy ⟨hxt, (lt_min_iff.mp ht).1⟩)
    (hz ⟨hxt, (lt_min_iff.mp ht).2⟩)

theorem fromLeft_subsingleton (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) (x : ℝ) :
    (fromLeft h B x).Subsingleton := by
  rintro C ⟨hc, y, hyx, hy⟩ D ⟨hd, z, hzx, hz⟩
  obtain ⟨t, ht, htx⟩ := exists_between (max_lt hyx hzx)
  exact eq_of_common_parameter htwo hc hd (hy ⟨(max_lt_iff.mp ht).1, htx⟩)
    (hz ⟨(max_lt_iff.mp ht).2, htx⟩)

theorem interval_right {I : Set ℝ} (hi : OrdConnected I) {x y : ℝ}
    (hx : x ∈ closure I) (hy : y ∈ I) : Ioo x y ⊆ I := by
  intro z hz
  obtain ⟨w, hwz, hw⟩ := mem_closure_iff.mp hx (Iio z) isOpen_Iio hz.1
  exact hi.out hw hy ⟨le_of_lt hwz, hz.2.le⟩

theorem interval_left {I : Set ℝ} (hi : OrdConnected I) {x y : ℝ}
    (hx : x ∈ closure I) (hy : y ∈ I) : Ioo y x ⊆ I := by
  intro z hz
  obtain ⟨w, hzw, hw⟩ := mem_closure_iff.mp hx (Ioi z) isOpen_Ioi hz.2
  exact hi.out hy hw ⟨hz.1.le, le_of_lt hzw⟩

private theorem end_of_projection (hc : C ∈ components h B) {I : Set ℝ}
    (hi : OrdConnected I) (hs : I ⊆ used C) (hne : I.Nonempty)
    (hout : ¬ closure I ⊆ domain B) :
    C ∈ fromRight h B (-B) ∪ fromLeft h B 0 ∪ fromRight h B 0 ∪ fromLeft h B B := by
  obtain ⟨x, hx, hxout⟩ := not_subset.mp hout
  obtain ⟨y, hy⟩ := hne
  have hT := hs.trans (used_subset hc)
  have hyT := hT hy
  have hxB : x ∈ Icc (-B) B :=
    closure_minimal (hT.trans (sdiff_subset.trans Ioo_subset_Icc_self)) isClosed_Icc hx
  rcases hxB.1.eq_or_lt with h | hl
  · subst x
    exact .inl (.inl (.inl ⟨hc, y, hyT.1.1, (interval_right hi hx hy).trans hs⟩))
  rcases hxB.2.eq_or_lt with h | hr
  · subst x
    exact .inr ⟨hc, y, hyT.1.2, (interval_left hi hx hy).trans hs⟩
  have hx0 : x = 0 := by_contra fun h => hxout ⟨⟨hl, hr⟩, h⟩
  subst x
  rcases lt_or_gt_of_ne (show y ≠ 0 from hyT.2) with hy0 | h0y
  · exact .inl (.inl (.inr ⟨hc, y, hy0, (interval_left hi hx hy).trans hs⟩))
  · exact .inl (.inr ⟨hc, y, h0y, (interval_right hi hx hy).trans hs⟩)

/-- The four one-sided approaches are the only ways to leave the domain. -/
theorem four_ends : exceptional h B ⊆
    fromRight h B (-B) ∪ fromLeft h B 0 ∪ fromRight h B 0 ∪ fromLeft h B B := by
  rintro C ⟨hc, hout⟩
  have hconn := component_connected hc
  obtain ⟨h₁, h₂⟩ := projections hconn.2
  rcases hout with hL | hR
  · exact end_of_projection hc h₁ subset_union_left (hconn.nonempty.image _) hL
  · exact end_of_projection hc h₂ subset_union_right (hconn.nonempty.image _) hR

theorem exceptional_encard_le_four (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    (exceptional h B).encard ≤ 4 := by
  have hr (x : ℝ) := encard_le_one_iff_subsingleton.mpr (fromRight_subsingleton htwo x)
  have hl (x : ℝ) := encard_le_one_iff_subsingleton.mpr (fromLeft_subsingleton htwo x)
  refine (encard_mono four_ends).trans ((encard_union_le _ _).trans ?_)
  exact add_le_add ((encard_union_le _ _).trans (add_le_add
    ((encard_union_le _ _).trans (add_le_add (hr (-B)) (hl 0))) (hr 0))) (hl B)

theorem exceptional_finite (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    (exceptional h B).Finite :=
  finite_of_encard_le_coe (k := 4) (exceptional_encard_le_four htwo)

/-- An approach to the origin forces every pair to straddle the puncture. -/
theorem opposite_sides (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (h0 : (0, 0) ∈ closure C) :
    ∀ p ∈ C, p.1 < 0 ∧ 0 < p.2 := by
  have hs := component_subset hc
  have hd := (pair_projections htwo hs).2.2
  have hsep := Fold.ordered_closure (component_connected hc).2 (fun _ hp => (hs hp).2.1) hd
  intro p hp
  have h₁ : p.1 ≠ 0 := (hs hp).1.1.2
  have h₂ : p.2 ≠ 0 := (hs hp).1.2.2
  exact ⟨(hsep _ (subset_closure hp) _ h0).lt_of_ne h₁,
    (hsep _ h0 _ (subset_closure hp)).lt_of_ne h₂.symm⟩

/-- Each projection contains a whole short tail up to the puncture. -/
theorem both_tails (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (h0 : (0, 0) ∈ closure C) :
    ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (a, b) ∈ C ∧
      Ico a 0 ⊆ Prod.fst '' C ∧ Ioc 0 b ⊆ Prod.snd '' C := by
  have hconn := component_connected hc
  obtain ⟨⟨a, b⟩, hab⟩ := hconn.nonempty
  obtain ⟨ha, hb⟩ := opposite_sides htwo hc h0 _ hab
  obtain ⟨hi, hj⟩ := projections hconn.2
  have ha' : a ∈ Prod.fst '' C := mem_image_of_mem _ hab
  have hb' : b ∈ Prod.snd '' C := mem_image_of_mem _ hab
  have hleft : (0 : ℝ) ∈ closure (Prod.fst '' C) := mem_closure_image continuous_fst.continuousAt h0
  have hright : (0 : ℝ) ∈ closure (Prod.snd '' C) := mem_closure_image continuous_snd.continuousAt h0
  refine ⟨a, b, ha, hb, hab, ?_, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact ha'
    · exact interval_left hi hleft ha' ⟨h, ht.2⟩
  · intro t ht
    rcases ht.2.eq_or_lt with rfl | h
    · exact hb'
    · exact interval_right hj hright hb' ⟨ht.1, h⟩

/-- A component reaching the origin uses both inner ends. -/
theorem origin_ends (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (h0 : (0, 0) ∈ closure C) :
    C ∈ fromLeft h B 0 ∩ fromRight h B 0 := by
  obtain ⟨a, b, ha, hb, _, hl, hr⟩ := both_tails htwo hc h0
  exact ⟨⟨hc, a, ha, Ioo_subset_Ico_self.trans (hl.trans subset_union_left)⟩,
    ⟨hc, b, hb, Ioo_subset_Ioc_self.trans (hr.trans subset_union_right)⟩⟩

theorem origin_subsingleton (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    {C ∈ components h B | (0, 0) ∈ closure C}.Subsingleton := by
  intro C hc D hd
  exact fromLeft_subsingleton htwo 0 (origin_ends htwo hc.1 hc.2).1
    (origin_ends htwo hd.1 hd.2).1

/-- After shrinking around the puncture, all exceptional components not
accumulating at the origin have disappeared from the square. -/
theorem shrink (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    ∃ δ > 0, ∀ C ∈ exceptional h B, ∀ p ∈ C, |p.1| < δ → |p.2| < δ →
      (0, 0) ∈ closure C := by
  let F := {C ∈ exceptional h B | (0, 0) ∉ closure C}
  have hF : F.Finite := (exceptional_finite htwo).subset (fun _ hx => hx.1)
  have hk : IsClosed (⋃ C ∈ F, closure C) := hF.isClosed_biUnion (fun _ _ => isClosed_closure)
  have hz : ((0, 0) : ℝ × ℝ) ∈ (⋃ C ∈ F, closure C)ᶜ := by
    intro he
    obtain ⟨C, hc, h0⟩ := mem_iUnion₂.mp he
    exact hc.2 h0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hk.isOpen_compl _ hz
  refine ⟨δ, hδ, ?_⟩
  intro C hc p hp h₁ h₂
  by_contra hn
  have hnear : p ∈ Metric.ball ((0, 0) : ℝ × ℝ) δ := by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using And.intro h₁ h₂
  exact hball hnear (mem_iUnion₂.mpr ⟨C, ⟨hc, hn⟩, subset_closure hp⟩)

variable [TopologicalSpace Y] [T2Space Y]

/-- For the bounded parameter domain, both projection closures are
automatically compact. Thus the fold classification applies away from the ends. -/
theorem fold_of_nonexceptional (hh : ContinuousOn h (domain B))
    (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2)
    (hc : C ∈ components h B) (he : C ∉ exceptional h B) (hn : ¬ IsCompact C) :
    ∃ a u b, Fold.IsFold C a u b ∧ Icc a b ⊆ domain B ∧ h a = h b := by
  have ht : closure (Prod.fst '' C) ⊆ domain B ∧ closure (Prod.snd '' C) ⊆ domain B := by
    constructor
    · by_contra h
      exact he ⟨hc, .inl h⟩
    · by_contra h
      exact he ⟨hc, .inr h⟩
  have hk {I : Set ℝ} (hs : closure I ⊆ domain B) : IsCompact (closure I) :=
    isCompact_Icc.of_isClosed_subset isClosed_closure
      (hs.trans (sdiff_subset.trans Ioo_subset_Icc_self))
  obtain ⟨p, _, hp⟩ := hc
  exact Fold.classify hh htwo hp hn (hk ht.1) (hk ht.2) ht.1 ht.2

/-- On sufficiently short tails, every noncompact component that still
contributes a pair is either the unique two-tail case or a fold. -/
theorem near_origin (hh : ContinuousOn h (domain B))
    (htwo : ∀ v, {s ∈ domain B | h s = v}.encard ≤ 2) :
    ∃ δ > 0, ∀ C ∈ components h B, ¬ IsCompact C → ∀ p ∈ C, |p.1| < δ → |p.2| < δ →
      (0, 0) ∈ closure C ∨ ∃ a u b, Fold.IsFold C a u b ∧ Icc a b ⊆ domain B ∧ h a = h b := by
  obtain ⟨δ, hδ, hs⟩ := shrink htwo
  refine ⟨δ, hδ, ?_⟩
  intro C hc hn p hp h₁ h₂
  by_cases he : C ∈ exceptional h B
  · exact .inl (hs C he p hp h₁ h₂)
  · exact .inr (fold_of_nonexceptional hh htwo hc he hn)

end Quadrisecants.EndsOfPairs
