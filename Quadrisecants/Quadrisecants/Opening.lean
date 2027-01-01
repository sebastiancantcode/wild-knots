import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# Opening the vertical fibers of a contact chart

Only the contact where both the old height and the width parameter vanish
uses a side label. It may be chosen independently for different visits.
The continuity results allow the labels to vary arbitrarily off the contacts.
-/

noncomputable section
namespace Quadrisecants.Opening

open Set Filter
open scoped Topology

variable {a δ σ τ y z : ℝ}

/-- The clipped quotient, with the side label at a contact. -/
def clip (δ σ y : ℝ) : ℝ :=
  if max δ |y| = 0 then σ else y / max δ |y|

/-- New vertical coordinate. On the assigned paths the labels are ±1. -/
def value (a δ σ y : ℝ) : ℝ :=
  (1 - a) * y + a * clip δ σ y

@[simp] theorem clip_contact (σ : ℝ) : clip 0 σ 0 = σ := by simp [clip]

theorem clip_eq_div (h : 0 < max δ |y|) : clip δ σ y = y / max δ |y| :=
  ite_eq_right h.ne'

theorem clip_eq_one (hy : 0 < y) (h : δ ≤ |y|) : clip δ σ y = 1 := by
  have hp := hy.trans_le ((le_abs_self y).trans (le_max_right δ _))
  rw [clip_eq_div hp, max_eq_right h, abs_of_pos hy, div_self hy.ne']

theorem clip_eq_neg_one (hy : y < 0) (h : δ ≤ |y|) : clip δ σ y = -1 := by
  have hp := (abs_pos.mpr hy.ne).trans_le (le_max_right δ _)
  rw [clip_eq_div hp, max_eq_right h, abs_of_neg hy, div_neg, div_self hy.ne]

theorem abs_clip_le (hσ : |σ| ≤ 1) : |clip δ σ y| ≤ 1 := by
  have hd : 0 ≤ max δ |y| := (abs_nonneg y).trans (le_max_right _ _)
  rcases hd.eq_or_lt with h | h
  · simpa only [clip, ite_eq_left h.symm] using hσ
  rw [clip_eq_div h, abs_div, abs_of_pos h, div_le_one h]
  exact le_max_right _ _

/-- Agreement with the displayed formula of §2.3 when the width is positive. -/
theorem clip_eq_clamp (hδ : 0 < δ) :
    clip δ σ y = max (-1) (min 1 (y / δ)) := by
  by_cases h : δ ≤ |y|
  · rcases lt_or_gt_of_ne (abs_pos.mp (hδ.trans_le h)) with hy | hy
    · have hd : y / δ ≤ -1 := (div_le_iff₀ hδ).mpr (by
        rw [abs_of_neg hy] at h
        linarith)
      rw [clip_eq_neg_one hy h, max_eq_left ((min_le_right _ _).trans hd)]
    · have hd : 1 ≤ y / δ := (le_div_iff₀ hδ).mpr (by
        rw [abs_of_pos hy] at h
        rwa [one_mul])
      rw [clip_eq_one hy h, min_eq_left hd, max_eq_right (by linarith : (-1 : ℝ) ≤ 1)]
  have h' := (lt_of_not_ge h).le
  have hr : |y / δ| ≤ 1 := by
    rw [abs_div, abs_of_pos hδ, div_le_one hδ]
    exact h'
  rw [clip_eq_div (hδ.trans_le (le_max_left _ _)), max_eq_left h',
    min_eq_right (abs_le.mp hr).2, max_eq_right (abs_le.mp hr).1]

/-- The clipped term is ordered across distinct old heights, even if
the two visits carry different labels. -/
theorem clip_le_clip (hσ : |σ| ≤ 1) (hτ : |τ| ≤ 1) (hyz : y < z) :
    clip δ σ y ≤ clip δ τ z := by
  rcases le_or_gt δ 0 with hd | hd
  · by_cases hy : y < 0
    · rw [clip_eq_neg_one hy (hd.trans (abs_nonneg _))]
      exact (abs_le.mp (abs_clip_le hτ)).1
    have hz := (le_of_not_gt hy).trans_lt hyz
    rw [clip_eq_one hz (hd.trans (abs_nonneg _))]
    exact (abs_le.mp (abs_clip_le hσ)).2
  rw [clip_eq_clamp hd, clip_eq_clamp hd]
  exact max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right hyz.le hd.le))

theorem monotone_clip (δ : ℝ) (hσ : |σ| ≤ 1) : Monotone (clip δ σ) := by
  intro y z hyz
  rcases hyz.eq_or_lt with rfl | h
  · exact le_rfl
  exact clip_le_clip hσ hσ h

@[simp] theorem value_zero (δ σ y : ℝ) : value 0 δ σ y = y := by simp [value]

@[simp] theorem value_contact (a σ : ℝ) : value a 0 σ 0 = a * σ := by simp [value]

theorem value_top (hδ : δ ≤ 1) : value a δ σ 1 = 1 := by
  rw [value, clip_eq_one zero_lt_one (by simpa), mul_one, mul_one, sub_add_cancel]

theorem value_bottom (hδ : δ ≤ 1) : value a δ σ (-1) = -1 := by
  rw [value, clip_eq_neg_one (by linarith) (by simpa)]
  linarith

theorem value_lt_value (ha : 0 ≤ a) (ha' : a < 1) (hσ : |σ| ≤ 1) (hτ : |τ| ≤ 1)
    (hyz : y < z) : value a δ σ y < value a δ τ z :=
  add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hyz (sub_pos.mpr ha'))
    (mul_le_mul_of_nonneg_left (clip_le_clip hσ hτ hyz) ha)

theorem strictMono_value (δ : ℝ) (ha : 0 ≤ a) (ha' : a < 1) (hσ : |σ| ≤ 1) :
    StrictMono (value a δ σ) :=
  fun _ _ => value_lt_value ha ha' hσ hσ

theorem value_mem_Icc (ha : 0 ≤ a) (ha' : a < 1) (hδ : δ ≤ 1) (hσ : |σ| ≤ 1)
    (hy : y ∈ Icc (-1) 1) : value a δ σ y ∈ Icc (-1) 1 := by
  have hm := (strictMono_value δ ha ha' hσ).monotone
  exact ⟨(value_bottom hδ).symm.trans_le (hm hy.1), (hm hy.2).trans_eq (value_top hδ)⟩

theorem value_mem_Ioo (ha : 0 ≤ a) (ha' : a < 1) (hδ : δ ≤ 1) (hσ : |σ| ≤ 1)
    (hy : y ∈ Ioo (-1) 1) : value a δ σ y ∈ Ioo (-1) 1 := by
  have hm := strictMono_value δ ha ha' hσ
  exact ⟨(value_bottom hδ).symm.trans_lt (hm hy.1), (hm hy.2).trans_eq (value_top hδ)⟩

/-- Uniform displacement estimate before any ambient extension. -/
theorem abs_value_sub_le (ha : 0 ≤ a) (hσ : |σ| ≤ 1) (hy : |y| ≤ 1) :
    |value a δ σ y - y| ≤ 2 * a := by
  have he : value a δ σ y - y = a * (clip δ σ y - y) := by
    unfold value
    linarith
  rw [he, abs_mul, abs_of_nonneg ha, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ ha
  exact (abs_sub _ _).trans (by linarith only [abs_clip_le (δ := δ) (y := y) hσ, hy])

theorem value_eq_of_off (h : 0 < δ ∨ y ≠ 0) : value a δ σ y = value a δ τ y := by
  have hp : 0 < max δ |y| := lt_max_iff.mpr (h.imp_right abs_pos.mpr)
  rw [value, value, clip_eq_div hp, clip_eq_div hp]

/-- Exact collision criterion. The size only has to be positive on contact
fibers. Off a contact the choice of label plays no role. -/
theorem value_eq_iff (ha : 0 ≤ a) (ha' : a < 1) (hδ : 0 ≤ δ) (hap : δ = 0 → 0 < a)
    (hσ : |σ| ≤ 1) (hτ : |τ| ≤ 1) :
    value a δ σ y = value a δ τ z ↔ y = z ∧ (δ = 0 → y = 0 → σ = τ) := by
  constructor
  · intro h
    have he : y = z := by
      rcases lt_trichotomy y z with hl | he | hg
      · exact ((value_lt_value ha ha' hσ hτ hl).ne h).elim
      · exact he
      exact ((value_lt_value ha ha' hτ hσ hg).ne h.symm).elim
    refine ⟨he, fun hd hy => ?_⟩
    rw [← he, hd, hy, value_contact, value_contact] at h
    exact mul_left_cancel₀ (hap hd).ne' h
  rintro ⟨rfl, hs⟩
  rcases hδ.eq_or_lt with hd | hd
  · by_cases hy : y = 0
    · rw [hs hd.symm hy]
    exact value_eq_of_off (.inr hy)
  exact value_eq_of_off (.inl hd)

/-- A contact whose amplitude has tapered to zero stays coincident
regardless of the two labels. -/
theorem value_eq_iff_taper (ha : 0 ≤ a) (ha' : a < 1) (hδ : 0 ≤ δ)
    (hσ : |σ| ≤ 1) (hτ : |τ| ≤ 1) :
    value a δ σ y = value a δ τ z ↔ y = z ∧ (δ = 0 → y = 0 → 0 < a → σ = τ) := by
  rcases ha.eq_or_lt with h0 | hp
  · simp [← h0]
  simpa only [hp, true_implies] using
    (value_eq_iff (y := y) (z := z) ha ha' hδ (fun _ => hp) hσ hτ)

/-- The two designated copies of the old contact are the ends of the gap. -/
theorem split_contact (ha : 0 < a) :
    value a 0 (-1) 0 = -a ∧ value a 0 1 0 = a ∧ value a 0 (-1) 0 < value a 0 1 0 := by
  simp [ha]

theorem outside_gap (ha' : a < 1) (hy : y ≠ 0) : value a 0 σ y < -a ∨ a < value a 0 σ y := by
  rcases lt_or_gt_of_ne hy with h | h
  · left
    rw [value, clip_eq_neg_one h (abs_nonneg _)]
    linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr ha') h]
  right
  rw [value, clip_eq_one h (abs_nonneg _)]
  linarith only [mul_pos (sub_pos.mpr ha') h]

/-- On a designated side, only visits at height zero need the designated
label. The bound on δ puts all nonzero visits in the saturated region. -/
def OnSide (s δ σ y : ℝ) : Prop :=
  0 ≤ s * y ∧ δ ≤ |y| ∧ (y = 0 → σ = s)

theorem value_of_side {s : ℝ} (hs : s = 1 ∨ s = -1) (h : OnSide s δ σ y) :
    value a δ σ y = (1 - a) * y + a * s := by
  obtain ⟨hy, hd, he⟩ := h
  suffices hclip : clip δ σ y = s by rw [value, hclip]
  rcases lt_trichotomy y 0 with hn | h0 | hp
  · rw [clip_eq_neg_one hn hd]
    rcases hs with rfl | rfl
    · linarith
    · rfl
  · rw [clip, max_eq_right hd, h0, abs_zero, ite_eq_left rfl, he h0]
  rw [clip_eq_one hp hd]
  rcases hs with rfl | rfl
  · rfl
  · linarith

theorem value_upper (hy : 0 ≤ y) (hd : δ ≤ |y|) :
    value a δ 1 y = (1 - a) * y + a := by
  simpa only [mul_one] using value_of_side (a := a) (σ := 1) (.inl rfl)
    ⟨by simpa using hy, hd, fun _ => rfl⟩

theorem value_lower (hy : y ≤ 0) (hd : δ ≤ |y|) :
    value a δ (-1) y = (1 - a) * y - a := by
  simpa only [mul_neg_one, sub_eq_add_neg] using value_of_side (a := a) (σ := -1) (.inr rfl)
    ⟨by simpa using hy, hd, fun _ => rfl⟩

section Continuity

variable {X : Type*} [TopologicalSpace X] {S : Set X} {t : X} {A D L Y : X → ℝ}

/-- Away from the contacts the denominator stays nonzero locally.
In particular no regularity of the label function is needed. -/
theorem continuousWithinAt_value_of_off (ha : ContinuousWithinAt A S t)
    (hd : ContinuousWithinAt D S t) (hy : ContinuousWithinAt Y S t) (h : 0 < D t ∨ Y t ≠ 0) :
    ContinuousWithinAt (fun u => value (A u) (D u) (L u) (Y u)) S t := by
  have hm : ContinuousWithinAt (fun u => max (D u) |Y u|) S t := hd.sup hy.abs
  have hp : 0 < max (D t) |Y t| := lt_max_iff.mpr (h.imp_right abs_pos.mpr)
  have hc : ContinuousWithinAt (fun u => clip (D u) (L u) (Y u)) S t := by
    apply (hy.div hm hp.ne').congr_of_eventuallyEq _ (clip_eq_div hp)
    exact (hm.tendsto.eventually_ne hp.ne').mono fun _ hu => ite_eq_right hu
  exact ((continuousWithinAt_const.sub ha).mul hy).add (ha.mul hc)

theorem continuousAt_value_of_off (ha : ContinuousAt A t) (hd : ContinuousAt D t)
    (hy : ContinuousAt Y t) (h : 0 < D t ∨ Y t ≠ 0) :
    ContinuousAt (fun u => value (A u) (D u) (L u) (Y u)) t :=
  (continuousWithinAt_univ _ _).mp (continuousWithinAt_value_of_off ha.continuousWithinAt
    hd.continuousWithinAt hy.continuousWithinAt h)

/-- Local extension through a contact on either designated path. -/
theorem continuousWithinAt_value_of_side {s : ℝ} (hs : s = 1 ∨ s = -1) (ht : t ∈ S)
    (ha : ContinuousWithinAt A S t) (hy : ContinuousWithinAt Y S t)
    (h : ∀ᶠ u in 𝓝[S] t, OnSide s (D u) (L u) (Y u)) :
    ContinuousWithinAt (fun u => value (A u) (D u) (L u) (Y u)) S t := by
  have hc : ContinuousWithinAt (fun u => (1 - A u) * Y u + A u * s) S t :=
    ((continuousWithinAt_const.sub ha).mul hy).add (ha.mul continuousWithinAt_const)
  exact hc.congr_of_eventuallyEq_of_mem (h.mono fun _ hu => value_of_side hs hu) ht

/-- The entire tracked prescription is continuous if every contact visit
has a relative neighborhood on its assigned side. -/
theorem continuousOn_value (ha : ContinuousOn A S) (hd : ContinuousOn D S)
    (hy : ContinuousOn Y S) (hn : ∀ t ∈ S, 0 ≤ D t)
    (hs : ∀ t ∈ S, D t = 0 → Y t = 0 →
      ∃ s, (s = 1 ∨ s = -1) ∧ ∀ᶠ u in 𝓝[S] t, OnSide s (D u) (L u) (Y u)) :
    ContinuousOn (fun u => value (A u) (D u) (L u) (Y u)) S := by
  intro t ht
  by_cases h : 0 < D t ∨ Y t ≠ 0
  · exact continuousWithinAt_value_of_off (ha t ht) (hd t ht) (hy t ht) h
  have hd0 := le_antisymm (le_of_not_gt (fun h' => h (.inl h'))) (hn t ht)
  have hy0 := not_ne_iff.mp (fun h' => h (.inr h'))
  obtain ⟨s, hsign, hside⟩ := hs t ht hd0 hy0
  exact continuousWithinAt_value_of_side hsign ht (ha t ht) (hy t ht) hside

/-- Only contacts opened by a positive amplitude require a designated
side. At a zero of the amplitude the two displacement bounds converge
to the old height. -/
theorem continuousOn_value_taper (ha : ContinuousOn A S) (hd : ContinuousOn D S)
    (hy : ContinuousOn Y S) (hn : ∀ t ∈ S, 0 ≤ D t) (ha0 : ∀ t ∈ S, 0 ≤ A t)
    (hl : ∀ t ∈ S, |L t| ≤ 1) (hy1 : ∀ t ∈ S, |Y t| ≤ 1)
    (hs : ∀ t ∈ S, D t = 0 → Y t = 0 → 0 < A t →
      ∃ s, (s = 1 ∨ s = -1) ∧ ∀ᶠ u in 𝓝[S] t, OnSide s (D u) (L u) (Y u)) :
    ContinuousOn (fun u => value (A u) (D u) (L u) (Y u)) S := by
  intro t ht
  rcases (ha0 t ht).eq_or_lt with h0 | hp
  · have hlim : Tendsto (fun u => 2 * A u) (𝓝[S] t) (𝓝 0) := by
      simpa only [← h0, mul_zero] using
        (tendsto_const_nhds (x := (2 : ℝ))).mul (ha t ht).tendsto
    have hlo : Tendsto (fun u => Y u - 2 * A u) (𝓝[S] t) (𝓝 (Y t)) := by
      simpa only [sub_zero] using (hy t ht).tendsto.sub hlim
    have hhi : Tendsto (fun u => Y u + 2 * A u) (𝓝[S] t) (𝓝 (Y t)) := by
      simpa only [add_zero] using (hy t ht).tendsto.add hlim
    have hb (u) (hu : u ∈ S) := abs_le.mp
      (abs_value_sub_le (δ := D u) (ha0 u hu) (hl u hu) (hy1 u hu))
    change Tendsto (fun u => value (A u) (D u) (L u) (Y u)) (𝓝[S] t)
      (𝓝 (value (A t) (D t) (L t) (Y t)))
    rw [← h0, value_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [self_mem_nhdsWithin] with u hu
      linarith only [(hb u hu).1]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      linarith only [(hb u hu).2]
  by_cases h : 0 < D t ∨ Y t ≠ 0
  · exact continuousWithinAt_value_of_off (ha t ht) (hd t ht) (hy t ht) h
  have hd0 := le_antisymm (le_of_not_gt (fun h' => h (.inl h'))) (hn t ht)
  have hy0 := not_ne_iff.mp (fun h' => h (.inr h'))
  obtain ⟨s, hsign, hside⟩ := hs t ht hd0 hy0 hp
  exact continuousWithinAt_value_of_side hsign ht (ha t ht) (hy t ht) hside

theorem continuousOn_value_upper (ha : ContinuousOn A S) (hy : ContinuousOn Y S)
    (h : ∀ t ∈ S, 0 ≤ Y t ∧ D t ≤ |Y t|) :
    ContinuousOn (fun u => value (A u) (D u) 1 (Y u)) S := by
  have hc : ContinuousOn (fun t => (1 - A t) * Y t + A t) S :=
    ((continuousOn_const.sub ha).mul hy).add ha
  exact hc.congr fun t ht => value_upper (h t ht).1 (h t ht).2

theorem continuousOn_value_lower (ha : ContinuousOn A S) (hy : ContinuousOn Y S)
    (h : ∀ t ∈ S, Y t ≤ 0 ∧ D t ≤ |Y t|) :
    ContinuousOn (fun u => value (A u) (D u) (-1) (Y u)) S := by
  have hc : ContinuousOn (fun t => (1 - A t) * Y t - A t) S :=
    ((continuousOn_const.sub ha).mul hy).sub ha
  exact hc.congr fun t ht => value_lower (h t ht).1 (h t ht).2

end Continuity

/-- An ordinary fiber covers the entire vertical interval. -/
theorem image_Icc_of_pos (ha : 0 ≤ a) (ha' : a < 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hσ : |σ| ≤ 1) : value a δ σ '' Icc (-1) 1 = Icc (-1) 1 := by
  have hc : ContinuousOn (value a δ σ) (Icc (-1) 1) := by
    intro y _
    exact continuousWithinAt_value_of_off (L := fun _ => σ) continuousWithinAt_const
      continuousWithinAt_const continuousWithinAt_id (.inl hd)
  apply Subset.antisymm
  · rintro _ ⟨y, hy, rfl⟩
    exact value_mem_Icc ha ha' hd' hσ hy
  simpa only [value_bottom hd', value_top hd'] using
    intermediate_value_Icc (by linarith : (-1 : ℝ) ≤ 1) hc

/-- On a contact fiber with its contact deleted, the image misses precisely
the closed gap. Its endpoints are supplied by the two designated visits. -/
theorem image_punctured_Icc (ha : 0 ≤ a) (ha' : a < 1) (σ : ℝ) :
    value a 0 σ '' (Icc (-1) 1 \ {0}) = Icc (-1) 1 \ Icc (-a) a := by
  have hp := sub_pos.mpr ha'
  ext z
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    change y ≠ 0 at hy0
    rw [value_eq_of_off (τ := 1) (.inr hy0)]
    refine ⟨value_mem_Icc ha ha' zero_le_one (by simp) hy, fun h => ?_⟩
    exact (outside_gap (σ := 1) ha' hy0).elim (not_lt.mpr h.1) (not_lt.mpr h.2)
  rintro ⟨⟨hz₁, hz₂⟩, hout⟩
  by_cases hz : z < -a
  · have hy : (z + a) / (1 - a) < 0 := div_neg_of_neg_of_pos (by linarith) hp
    refine ⟨(z + a) / (1 - a), ⟨⟨(le_div_iff₀ hp).mpr (by linarith), hy.le.trans zero_le_one⟩,
      hy.ne⟩, ?_⟩
    rw [value, clip_eq_neg_one hy (abs_nonneg _), mul_div_cancel₀ _ hp.ne']
    linarith
  have hz' : a < z := lt_of_not_ge (fun h => hout ⟨le_of_not_gt hz, h⟩)
  have hy := div_pos (sub_pos.mpr hz') hp
  refine ⟨(z - a) / (1 - a), ⟨⟨(by linarith : (-1 : ℝ) ≤ 0).trans hy.le,
    (div_le_iff₀ hp).mpr (by linarith)⟩, hy.ne'⟩, ?_⟩
  rw [value, clip_eq_one hy (abs_nonneg _), mul_div_cancel₀ _ hp.ne']
  linarith

end Quadrisecants.Opening
