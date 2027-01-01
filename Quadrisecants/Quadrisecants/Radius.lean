import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Patching local choices on the punctured interval of radii

Use the relation "a section with any allowed right endpoint value can
be found on every compact subinterval". This relation composes even when
the joining point is outside the requested subinterval. Connectedness then
handles compact intervals. Exhaustion permits arbitrarily fast oscillation
as the radius tends to zero.
-/

namespace Quadrisecants.Radius

open Set Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {R : ℝ → X → Prop}

def SectionOn (R : ℝ → X → Prop) (a b : ℝ) (f : ℝ → X) : Prop :=
  ContinuousOn f (Icc a b) ∧ ∀ t ∈ Icc a b, R t (f t)

def Lift (R : ℝ → X → Prop) (a b : ℝ) : Prop :=
  ∀ x, R b x → ∃ f, SectionOn R a b f ∧ f b = x

private lemma glue {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f g : ℝ → X} (hf : SectionOn R a b f) (hg : SectionOn R b c g)
    (h : f b = g b) :
    ∃ k, SectionOn R a c k ∧ EqOn k g (Icc b c) := by
  let k := fun r => if r ≤ b then f r else g r
  have h₁ : EqOn k f (Icc a b) := fun r hr => ite_eq_left hr.2
  have h₂ : EqOn k g (Icc b c) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr'
    · exact (ite_eq_left le_rfl).trans h
    · exact ite_eq_right (not_le.mpr hr')
  refine ⟨k, ⟨?_, ?_⟩, h₂⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hf.1.congr h₁).union_of_isClosed (hg.1.congr h₂) isClosed_Icc isClosed_Icc
  · intro t ht
    rcases le_total t b with hl | hr
    · have he : t ∈ Icc a b := ⟨ht.1,hl⟩
      rw [h₁ he]
      exact hf.2 t he
    · have he : t ∈ Icc b c := ⟨hr,ht.2⟩
      rw [h₂ he]
      exact hg.2 t he

private lemma join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h : Lift R a b) (j : Lift R b c) : Lift R a c := by
  intro x hx
  obtain ⟨g,hg,he⟩ := j _ hx
  obtain ⟨f,hf,h'⟩ := h _ (hg.2 b (left_mem_Icc.mpr hbc))
  obtain ⟨k,hk,eq⟩ := glue hab hbc hf hg h'
  exact ⟨k,hk,(eq (right_mem_Icc.mpr hbc)).trans he⟩

def LocalLift (R : ℝ → X → Prop) (B : ℝ) : Prop :=
  ∀ r ∈ Ioc 0 B, ∃ δ : ℝ, 0 < δ ∧
    ∀ a b, 0 < a → a ≤ b → b ≤ B → r - δ < a → b < r + δ → Lift R a b

theorem lift_compact {a b B : ℝ} (hl : LocalLift R B)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ B) : Lift R a b := by
  let P := fun u v : ℝ => ∀ s t, u ≤ s → s ≤ t → t ≤ v → Lift R s t
  have h : P a b := by
    refine isPreconnected_Ioc.induction₂' (s := Ioc 0 B) P ?_ ?_
      ⟨ha,hab.trans hb⟩ ⟨ha.trans_le hab,hb⟩
    · intro r hr
      obtain ⟨δ,hd,hδ⟩ := hl r hr
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioo_mem_nhds (show r - δ < r by linarith) (show r < r + δ by linarith))] with y hy hy'
      exact ⟨fun s t hs hst ht => hδ s t (hr.1.trans_le hs) hst (ht.trans hy.2)
          (by linarith) (ht.trans_lt hy'.2),
        fun s t hs hst ht => hδ s t (hy.1.trans_le hs) hst (ht.trans hr.2)
          (hy'.1.trans_le hs) (by linarith)⟩
    · intro x y z _ _ _ h₁ h₂ s t hs hst ht
      rcases le_total y s with hys | hsy
      · exact h₂ s t hys hst ht
      rcases le_total t y with hty | hyt
      · exact h₁ s t hs hst hty
      exact join hsy hyt (h₁ s y hs hsy le_rfl) (h₂ y t le_rfl hyt ht)
  exact h a b le_rfl hab le_rfl

/-- Extend any prescribed admissible outer value to all positive radii.
No limit at the missing endpoint is required. -/
theorem lift_punctured {B : ℝ} (hl : LocalLift R B) (hB : 0 < B)
    {x : X} (hx : R B x) :
    ∃ f, ContinuousOn f (Ioc 0 B) ∧ (∀ r ∈ Ioc 0 B, R r (f r)) ∧ f B = x := by
  classical
  let d := fun n : ℕ => B / (n + 1 : ℝ)
  have hd (n : ℕ) : 0 < d n :=
    div_pos hB (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
  have hanti : Antitone d := by
    intro n m h
    exact div_le_div_of_nonneg_left hB.le
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)
      (add_le_add_left (Nat.cast_le.mpr h) _)
  have hz : d 0 = B := by simp [d]
  have hb (n : ℕ) : d n ≤ B := (hanti (Nat.zero_le n)).trans_eq hz
  let S := fun n => {f : ℝ → X // SectionOn R (d n) B f ∧ f B = x}
  have init : Nonempty (S 0) := by
    obtain ⟨g,hg,e⟩ := lift_compact hl (hd 0) (hb 0) le_rfl _ hx
    exact ⟨g,hg,e⟩
  have step (n : ℕ) (s : S n) : ∃ t : S (n+1), EqOn t.val s.val (Icc (d n) B) := by
    have hle := hanti (Nat.le_succ n)
    obtain ⟨g,hg,e⟩ := lift_compact hl (hd (n+1)) hle (hb n) _
      (s.property.1.2 _ (left_mem_Icc.mpr (hb n)))
    obtain ⟨k,hk,he⟩ := glue hle (hb n) hg s.property.1 e
    exact ⟨⟨k,hk,(he (right_mem_Icc.mpr (hb n))).trans s.property.2⟩,he⟩
  let F : ∀ n, S n := Nat.rec (motive := S) init.some fun n s => (step n s).choose
  have stable {n m : ℕ} (h : n ≤ m) : EqOn (F m).val (F n).val (Icc (d n) B) := by
    induction m, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m h ih =>
      have e : EqOn (F (m+1)).val (F m).val (Icc (d m) B) := (step m (F m)).choose_spec
      exact (e.mono (Icc_subset_Icc (hanti h) le_rfl)).trans ih
  have small (t : ℝ) (ht : 0 < t) : ∃ n, d n < t := by
    obtain ⟨n, hn⟩ := exists_nat_gt (B / t)
    refine ⟨n, (div_lt_iff₀ (show 0 < (n:ℝ)+1 by positivity)).mpr ?_⟩
    rw [mul_comm]
    exact (div_lt_iff₀ ht).mp (by linarith)
  let f := fun t => if h : 0 < t then (F (small t h).choose).val t else x
  have eq (n : ℕ) : EqOn f (F n).val (Icc (d n) B) := by
    intro t ht
    have h := (hd n).trans_le ht.1
    simp only [f, dite_eq_left h]
    rcases le_total n (small t h).choose with hn | hn
    · exact stable hn ht
    · exact (stable hn ⟨(small t h).choose_spec.le,ht.2⟩).symm
  refine ⟨f, ?_, ?_, (eq 0 (right_mem_Icc.mpr (hb 0))).trans (F 0).property.2⟩
  · intro t ht
    obtain ⟨n,hn⟩ := small t ht.1
    have hm : Icc (d n) B ∈ 𝓝[Ioc 0 B] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hn)]
        with y hy hy'
      exact ⟨le_of_lt hy',hy.2⟩
    exact (((F n).property.1.1.congr (eq n)) t ⟨hn.le,ht.2⟩).mono_of_mem_nhdsWithin hm
  · intro t ht
    obtain ⟨n,hn⟩ := small t ht.1
    have hm : t ∈ Icc (d n) B := ⟨hn.le,ht.2⟩
    rw [eq n hm]
    exact (F n).property.1.2 t hm

end Quadrisecants.Radius

