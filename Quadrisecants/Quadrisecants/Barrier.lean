import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.Linarith

/-!
# A strictly increasing separator of two compact planar sets

One set is required to lie above the graph, the other below it. The only
allowed pair in the reverse coordinate order is the common origin. The
graph is the zero set of a difference of weighted one-sided distances.
-/

namespace Quadrisecants.Barrier

open Set

noncomputable section

variable {C s t u v : ℝ} {P Q : Set (ℝ × ℝ)}

private def cost (s t : ℝ) (p : ℝ × ℝ) : ℝ :=
  max 0 (s - p.1) + max 0 (p.2 - t)

private def gap (P : Set (ℝ × ℝ)) (s t : ℝ) : ℝ :=
  sInf (cost s t '' P)

private def weight (C s t : ℝ) : ℝ := 1 + C + s - t

private def term (C : ℝ) (P : Set (ℝ × ℝ)) (s t : ℝ) : ℝ :=
  weight C s t * gap P s t

private lemma weight_pos (hs : s ∈ Icc 0 C) (ht : t ∈ Icc 0 C) : 0 < weight C s t := by
  unfold weight
  linarith only [hs.1, ht.2]

private lemma cost_nonneg (s t : ℝ) (p : ℝ × ℝ) : 0 ≤ cost s t p :=
  add_nonneg (le_max_left _ _) (le_max_left _ _)

private lemma gap_nonneg (hp : P.Nonempty) (s t : ℝ) : 0 ≤ gap P s t := by
  apply le_csInf (hp.image _)
  rintro _ ⟨p, _, rfl⟩
  exact cost_nonneg s t p

private lemma gap_le (s t : ℝ) {p : ℝ × ℝ} (hp : p ∈ P) : gap P s t ≤ cost s t p := by
  apply csInf_le _ (mem_image_of_mem _ hp)
  refine ⟨0, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact cost_nonneg s t q

private lemma gap_mono (hp : P.Nonempty) (hs : s ≤ u) (ht : v ≤ t) :
    gap P s t ≤ gap P u v := by
  apply le_csInf (hp.image _)
  rintro _ ⟨p, h, rfl⟩
  exact (gap_le s t h).trans (add_le_add
    (max_le_max le_rfl (sub_le_sub hs le_rfl)) (max_le_max le_rfl (sub_le_sub le_rfl ht)))

private lemma term_nonneg (hp : P.Nonempty) (hs : s ∈ Icc 0 C) (ht : t ∈ Icc 0 C) :
    0 ≤ term C P s t := mul_nonneg (weight_pos hs ht).le (gap_nonneg hp s t)

private lemma term_zero {p : ℝ × ℝ} (hp : p ∈ P) (hs : s ≤ p.1) (ht : p.2 ≤ t) :
    term C P s t = 0 := by
  have h := gap_le s t hp
  rw [cost, max_eq_left (sub_nonpos.mpr hs), max_eq_left (sub_nonpos.mpr ht), add_zero] at h
  rw [term, le_antisymm h (gap_nonneg ⟨p, hp⟩ s t), mul_zero]

private lemma witness (kp : IsCompact P) (hp : P.Nonempty)
    (hs : s ∈ Icc 0 C) (ht : t ∈ Icc 0 C) (h : term C P s t = 0) :
    ∃ p ∈ P, s ≤ p.1 ∧ p.2 ≤ t := by
  have hg : gap P s t = 0 :=
    (mul_eq_zero.mp h).resolve_left (weight_pos hs ht).ne'
  have hc : Continuous (cost s t) := by unfold cost; fun_prop
  obtain ⟨p, hmem, he⟩ := kp.exists_sInf_image_eq hp hc.continuousOn
  have hz : cost s t p = 0 := he.symm.trans hg
  obtain ⟨ha, hb⟩ := (add_eq_zero_iff_of_nonneg (le_max_left _ _) (le_max_left _ _)).mp hz
  exact ⟨p, hmem, sub_nonpos.mp ((le_max_right _ _).trans ha.le),
    sub_nonpos.mp ((le_max_right _ _).trans hb.le)⟩

private lemma term_continuous (C : ℝ) (kp : IsCompact P) :
    Continuous (fun z : ℝ × ℝ => term C P z.1 z.2) := by
  have hg : Continuous (fun z : ℝ × ℝ => gap P z.1 z.2) := by
    apply kp.continuous_sInf (f := fun z : ℝ × ℝ => cost z.1 z.2)
    change Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) => cost z.1.1 z.1.2 z.2)
    unfold cost
    fun_prop
  exact (show Continuous (fun z : ℝ × ℝ => weight C z.1 z.2) by unfold weight; fun_prop).mul hg

private lemma term_mono (hp : P.Nonempty) (hs : s ∈ Icc 0 C) (ht : t ∈ Icc 0 C)
    (hu : s ≤ u) (hv : v ≤ t) : term C P s t ≤ term C P u v := by
  have hw : weight C s t ≤ weight C u v := sub_le_sub (add_le_add le_rfl hu) hv
  exact mul_le_mul hw (gap_mono hp hu hv) (gap_nonneg hp s t)
    ((weight_pos hs ht).le.trans hw)

/-- If a monotone term stays constant along a nontrivial step, its gap
at the far end must vanish, since its positive weight strictly increases. -/
private lemma flat_step (hp : P.Nonempty) (hs : s ∈ Icc 0 C) (ht : t ∈ Icc 0 C)
    (hu : s ≤ u) (hv : v ≤ t) (hne : s < u ∨ v < t)
    (h : term C P u v ≤ term C P s t) : term C P u v = 0 := by
  have hw : weight C s t < weight C u v := by
    unfold weight
    rcases hne with hne | hne <;> linarith
  rcases (gap_nonneg hp u v).eq_or_lt with hz | hz
  · rw [term, ← hz, mul_zero]
  exact absurd ((mul_le_mul_of_nonneg_left (gap_mono hp hu hv)
    (weight_pos hs ht).le).trans_lt (mul_lt_mul_of_pos_right hw hz)) (not_lt_of_ge h)

/- We store the lower set with its coordinates swapped. -/
private def compatible (P Q : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ Q, q.2 ≤ p.1 → p.2 ≤ q.1 → p = (0,0) ∧ q = (0,0)

private def balance (C : ℝ) (P Q : Set (ℝ × ℝ)) (s t : ℝ) : ℝ :=
  term C P s t - term C Q t s

private lemma balance_continuous {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (C : ℝ) (kp : IsCompact P) (kq : IsCompact Q) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z : X => balance C P Q (a z) (b z)) := by
  have h₁ := (term_continuous C kp).comp (ha.prodMk hb)
  have h₂ := (term_continuous C kq).comp (hb.prodMk ha)
  have h := h₁.sub h₂
  exact h

private lemma no_crossing (kp : IsCompact P) (kq : IsCompact Q)
    (hp : P.Nonempty) (hq : Q.Nonempty) (h : compatible P Q)
    (hs : s ∈ Icc 0 C) (ht : t ∈ Icc 0 C) (hu : u ∈ Icc 0 C) (hv : v ∈ Icc 0 C)
    (he : balance C P Q s t = 0) (he' : balance C P Q u v = 0)
    (hsu : s ≤ u) (hvt : v ≤ t) (hne : s < u ∨ v < t) : False := by
  have e : term C P s t = term C Q t s := sub_eq_zero.mp he
  have e' : term C P u v = term C Q v u := sub_eq_zero.mp he'
  have hpz := flat_step hp hs ht hsu hvt hne
    (e'.le.trans ((term_mono hq hv hu hvt hsu).trans e.ge))
  have hqz := flat_step hq hv hu hvt hsu hne.symm
    (e.ge.trans ((term_mono hp hs ht hsu hvt).trans e'.le))
  obtain ⟨p, hpm, hup, hpv⟩ := witness kp hp hu hv hpz
  obtain ⟨q, hqm, htq, hqs⟩ := witness kq hq ht hs hqz
  obtain ⟨rfl, rfl⟩ := h p hpm q hqm ((hqs.trans hsu).trans hup) ((hpv.trans hvt).trans htq)
  exact hne.elim (not_lt_of_ge (hup.trans hs.1)) (not_lt_of_ge (htq.trans hv.1))

private lemma root_unique (kp : IsCompact P) (kq : IsCompact Q)
    (hp : P.Nonempty) (hq : Q.Nonempty) (h : compatible P Q)
    (hs : s ∈ Icc 0 C) (ht : t ∈ Icc 0 C) (hv : v ∈ Icc 0 C)
    (he : balance C P Q s t = 0) (he' : balance C P Q s v = 0) : t = v := by
  rcases lt_trichotomy t v with hlt | heq | hgt
  · exact (no_crossing kp kq hp hq h hs hv hs ht he' he le_rfl hlt.le (.inr hlt)).elim
  · exact heq
  · exact (no_crossing kp kq hp hq h hs ht hs hv he he' le_rfl hgt.le (.inr hgt)).elim

private lemma exists_root (kp : IsCompact P) (kq : IsCompact Q)
    (ha : (C,C) ∈ P) (ho : (0,0) ∈ Q) (hs : s ∈ Icc 0 C) :
    ∃ t ∈ Icc 0 C, balance C P Q s t = 0 := by
  have hC := hs.1.trans hs.2
  have hc : Continuous (balance C P Q s) :=
    balance_continuous C kp kq (continuous_const (y := s)) (continuous_id (X := ℝ))
  apply intermediate_value_Icc' hC hc.continuousOn
  constructor
  · rw [balance, term_zero ha hs.2 le_rfl]
    exact sub_nonpos.mpr (term_nonneg ⟨_,ho⟩ (right_mem_Icc.mpr hC) hs)
  · rw [balance, term_zero ho le_rfl hs.1]
    exact sub_nonneg.mpr (term_nonneg ⟨_,ha⟩ hs (left_mem_Icc.mpr hC))

private lemma root_graph (hC : 0 ≤ C) (kp : IsCompact P) (kq : IsCompact Q)
    (ha : (C,C) ∈ P) (hp : (0,0) ∈ P) (hq : (0,0) ∈ Q) (h : compatible P Q) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 C) ∧ StrictMonoOn f (Icc 0 C) ∧ f 0 = 0 ∧
      ∀ s ∈ Icc 0 C, f s ∈ Icc 0 C ∧ balance C P Q s (f s) = 0 := by
  classical
  let ex := fun (s : ℝ) (hs : s ∈ Icc 0 C) => exists_root kp kq ha hq hs
  let f := fun s : ℝ => if hs : s ∈ Icc 0 C then (ex s hs).choose else 0
  have hf (s : ℝ) (hs : s ∈ Icc 0 C) : f s ∈ Icc 0 C ∧ balance C P Q s (f s) = 0 := by
    simp only [f, dite_eq_left hs]
    exact (ex s hs).choose_spec
  have hp' : P.Nonempty := ⟨_, hp⟩
  have hq' : Q.Nonempty := ⟨_, hq⟩
  refine ⟨f, ?_, ?_, ?_, hf⟩
  · let g : Icc 0 C → Icc 0 C := fun s => ⟨f s, (hf s s.2).1⟩
    have hg : Continuous g := by
      apply continuous_of_isClosed_graph
      have hgraph : Function.graph g =
          {z : Icc 0 C × Icc 0 C | balance C P Q z.1 z.2 = 0} := by
        ext ⟨s,t⟩
        change g s = t ↔ balance C P Q s t = 0
        constructor
        · rintro rfl
          exact (hf s s.2).2
        · intro ht
          exact Subtype.ext (root_unique kp kq hp' hq' h s.2 (hf s s.2).1 t.2 (hf s s.2).2 ht)
      rw [hgraph]
      have hc₁ : Continuous (fun z : Icc 0 C × Icc 0 C => z.1.val) := by fun_prop
      have hc₂ : Continuous (fun z : Icc 0 C × Icc 0 C => z.2.val) := by fun_prop
      exact isClosed_eq (balance_continuous C kp kq hc₁ hc₂) continuous_const
    exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg)
  · intro s hs u hu hsu
    exact lt_of_not_ge fun hle => no_crossing kp kq hp' hq' h hs (hf s hs).1 hu (hf u hu).1
      (hf s hs).2 (hf u hu).2 hsu.le hle (.inl hsu)
  · have h0 := left_mem_Icc.mpr hC
    apply root_unique kp kq hp' hq' h h0 (hf 0 h0).1 h0 (hf 0 h0).2
    rw [balance, term_zero hp le_rfl le_rfl, term_zero hq le_rfl le_rfl, sub_self]

/-- A continuous strictly increasing graph separates the two compact
sets, passing through the origin and avoiding every other point. -/
theorem separate {B : ℝ} (hB : 0 < B) {P N : Set (ℝ × ℝ)}
    (kp : IsCompact P) (kn : IsCompact N)
    (ps : P ⊆ Icc 0 B ×ˢ Icc 0 B) (ns : N ⊆ Icc 0 B ×ˢ Icc 0 B)
    (hp : (0,0) ∈ P) (hn : (0,0) ∈ N)
    (h : ∀ p ∈ P, ∀ n ∈ N, n.1 ≤ p.1 → p.2 ≤ n.2 → p = (0,0) ∧ n = (0,0)) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 B) ∧ StrictMonoOn f (Icc 0 B) ∧ f 0 = 0 ∧
      (∀ p ∈ P, p ≠ (0,0) → f p.1 < p.2) ∧ (∀ n ∈ N, n ≠ (0,0) → n.2 < f n.1) := by
  let C := B + 1
  have hBC : B < C := lt_add_one B
  have hsub : Icc 0 B ⊆ Icc 0 C := Icc_subset_Icc_right hBC.le
  -- Only the upper set needs a high anchor. The lower set already
  -- contains the origin, which supplies the opposite endpoint sign.
  let A := insert (C,C) P
  let Q := Prod.swap '' N
  have ka : IsCompact A := kp.insert _
  have kq : IsCompact Q := kn.image continuous_swap
  have ha : (0,0) ∈ A := mem_insert_of_mem _ hp
  have hq : (0,0) ∈ Q := ⟨_, hn, rfl⟩
  have hsep : compatible A Q := by
    rintro p hpa _ ⟨n, hnn, rfl⟩ h₁ h₂
    rcases hpa with rfl | hpm
    · exact (hBC.not_ge (h₂.trans (ns hnn).2.2)).elim
    · obtain ⟨e₁, e₂⟩ := h p hpm n hnn h₁ h₂
      exact ⟨e₁, by rw [e₂]; rfl⟩
  obtain ⟨f, hc, hm, h0, hf⟩ :=
    root_graph (hB.trans hBC).le ka kq (mem_insert _ _) ha hq hsep
  refine ⟨f, hc.mono hsub, hm.mono hsub, h0, ?_, ?_⟩
  · intro p hpm hne
    have hs := hsub (ps hpm).1
    obtain ⟨ht, he⟩ := hf _ hs
    by_contra! hle
    have hpa : p ∈ A := mem_insert_of_mem _ hpm
    have hz := (sub_eq_zero.mp he).symm.trans (term_zero hpa le_rfl hle)
    obtain ⟨q, hqm, htq, hqs⟩ := witness kq ⟨_,hq⟩ ht hs hz
    exact hne (hsep p hpa q hqm hqs (hle.trans htq)).1
  · intro n hnm hne
    have hs := hsub (ns hnm).1
    obtain ⟨ht, he⟩ := hf _ hs
    by_contra! hle
    have hnq : n.swap ∈ Q := ⟨n, hnm, rfl⟩
    have hz := (sub_eq_zero.mp he).trans (term_zero hnq hle le_rfl)
    obtain ⟨p, hpm, hsp, hpt⟩ := witness ka ⟨_,ha⟩ hs ht hz
    have heq := (hsep p hpm n.swap hnq hsp (hpt.trans hle)).2
    exact hne (congrArg Prod.swap heq)

end
end Quadrisecants.Barrier
