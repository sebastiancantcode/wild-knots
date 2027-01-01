import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Path
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Tactic.Linarith

/-!
# A sequence of consecutive arcs converging to a single endpoint

Concatenate first on the nonnegative half-line. Agreement at each
integer makes the concatenation continuous on the closed pieces.
Reparametrize by `t ↦ 1 / (1 - t) - 1` and use uniform convergence
of the entire arcs for continuity at the missing endpoint.
-/

noncomputable section
namespace Quadrisecants.Escaping

open Set Filter
open scoped Topology

variable {X : Type*} {e : ℕ → ℝ → X} {p : X}

private def run (e : ℕ → ℝ → X) (t : ℝ) : X := e ⌊t⌋₊ (t - ⌊t⌋₊)

private lemma fraction {x : ℝ} (hx : 0 ≤ x) :
    x - (⌊x⌋₊ : ℝ) ∈ Ico (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le hx),by linarith only [Nat.lt_floor_add_one x]⟩

private lemma run_piece (hj : ∀ n, e n 1 = e (n+1) 0) (n : ℕ) :
    EqOn (run e) (fun t => e n (t - n)) (Icc (n : ℝ) (n + 1)) := by
  intro t ht
  change e ⌊t⌋₊ (t - ⌊t⌋₊) = e n (t - n)
  rcases ht.2.eq_or_lt with rfl | hlt
  · rw [Nat.floor_add_one (Nat.cast_nonneg n),Nat.floor_natCast,Nat.cast_succ,sub_self,
      add_sub_cancel_left,hj]
  · rw [Nat.floor_eq_on_Ico n t ⟨ht.1,hlt⟩]

private lemma run_continuous [MetricSpace X] (hc : ∀ n, ContinuousOn (e n) (Icc 0 1))
    (hj : ∀ n, e n 1 = e (n+1) 0) : ContinuousOn (run e) (Ici 0) := by
  have piece (n : ℕ) : ContinuousOn (run e) (Icc (n : ℝ) (n + 1)) := by
    refine ContinuousOn.congr ?_ (run_piece hj n)
    exact (hc n).comp (continuous_id.sub continuous_const).continuousOn
      (fun t ht => ⟨sub_nonneg.mpr ht.1,by
        change t - (n : ℝ) ≤ 1
        linarith only [ht.2]⟩)
  have finite (n : ℕ) : ContinuousOn (run e) (Icc 0 (n : ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← Icc_union_Icc_eq_Icc (Nat.cast_nonneg n) (le_add_of_nonneg_right zero_le_one)]
      exact ih.union_of_isClosed (piece n) isClosed_Icc isClosed_Icc
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt x
  apply (finite n x ⟨hx,hn.le⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn)] with y hy hy'
  exact ⟨hy,le_of_lt hy'⟩

private lemma run_injective (hi : ∀ n, InjOn (e n) (Icc 0 1))
    (hsep : ∀ n m : ℕ, n < m → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      e n s = e m t → m = n+1 ∧ s = 1 ∧ t = 0) :
    InjOn (run e) (Ici 0) := by
  intro x hx y hy he
  have fx := fraction (show 0 ≤ x from hx)
  have fy := fraction (show 0 ≤ y from hy)
  have sx := Ico_subset_Icc_self fx
  have sy := Ico_subset_Icc_self fy
  unfold run at he
  rcases lt_trichotomy ⌊x⌋₊ ⌊y⌋₊ with h | h | h
  · exact (fx.2.ne (hsep _ _ h _ sx _ sy he).2.1).elim
  · rw [h] at he sx
    exact sub_left_inj.mp (hi _ sx sy he)
  · exact (fy.2.ne (hsep _ _ h _ sy _ sx he.symm).2.1).elim

private def stretch (t : ℝ) : ℝ := 1 / (1 - t) - 1

private lemma stretch_nonneg {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ stretch t := by
  apply sub_nonneg.mpr
  simpa only [div_one] using one_div_le_one_div_of_le (sub_pos.mpr ht.2)
    (sub_le_self (1 : ℝ) ht.1)

private lemma stretch_injective : Function.Injective stretch := by
  intro x y he
  have eq : 1 / (1 - x) = 1 / (1 - y) := sub_left_inj.mp he
  have h := congrArg (fun a : ℝ => 1 / a) eq
  simpa only [one_div_one_div,sub_right_inj] using h

private lemma stretch_onto {x : ℝ} (hx : 0 ≤ x) : ∃ t ∈ Ico (0 : ℝ) 1, stretch t = x := by
  have hp : 0 < x + 1 := add_pos_of_nonneg_of_pos hx zero_lt_one
  refine ⟨1 - 1 / (x + 1),⟨sub_nonneg.mpr ?_,sub_lt_self _ (one_div_pos.mpr hp)⟩,?_⟩
  · simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one
      (le_add_of_nonneg_left hx : 1 ≤ x + 1)
  · rw [stretch,sub_sub_cancel,one_div_one_div,add_sub_cancel_right]

/-- The completed concatenation. At every finite time, the next arc
owns the common endpoint of two consecutive arcs. -/
def join (e : ℕ → ℝ → X) (p : X) (t : ℝ) : X :=
  if t < 1 then run e (stretch t) else p

@[simp] lemma join_zero : join e p 0 = e 0 0 := by simp [join,run,stretch]
@[simp] lemma join_one : join e p 1 = p := by simp [join]

lemma join_continuous [MetricSpace X] (hc : ∀ n, ContinuousOn (e n) (Icc 0 1))
    (hj : ∀ n, e n 1 = e (n+1) 0)
    (hu : TendstoUniformlyOn e (fun _ => p) atTop (Icc (0 : ℝ) 1)) :
    ContinuousOn (join e p) (Icc 0 1) := by
  have hs : ContinuousOn stretch (Ico (0 : ℝ) 1) := by
    unfold stretch
    refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id) ?_).sub
      continuousOn_const
    exact fun _ ht => (sub_pos.mpr ht.2).ne'
  have hleft : ContinuousOn (join e p) (Ico 0 1) :=
    ((run_continuous hc hj).comp hs (fun _ ht => stretch_nonneg ht)).congr
      (fun _ ht => ite_eq_left ht.2)
  intro x hx
  rcases hx.2.eq_or_lt with rfl | hlt
  · apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
    have hpos : 0 < (N : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    refine ⟨1 / ((N : ℝ) + 1),one_div_pos.mpr hpos,?_⟩
    intro t ht hdist
    rcases ht.2.eq_or_lt with rfl | ht'
    · simpa using hε
    rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.2)] at hdist
    have hbound := one_div_lt_one_div_of_lt (sub_pos.mpr ht') hdist
    rw [one_div_one_div] at hbound
    have hidx : N ≤ ⌊stretch t⌋₊ := Nat.le_floor (by
      unfold stretch
      linarith only [hbound])
    rw [join_one,dist_comm,join,ite_eq_left ht']
    exact hN _ hidx _ (Ico_subset_Icc_self (fraction (stretch_nonneg ⟨ht.1,ht'⟩)))
  · apply (hleft x ⟨hx.1,hlt⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with t ht ht'
    exact ⟨ht.1,ht'⟩

lemma join_injective (hi : ∀ n, InjOn (e n) (Icc 0 1))
    (hsep : ∀ n m : ℕ, n < m → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      e n s = e m t → m = n+1 ∧ s = 1 ∧ t = 0)
    (hp : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, e n s ≠ p) :
    InjOn (join e p) (Icc 0 1) := by
  have hn (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : join e p t ≠ p := by
    rw [join,ite_eq_left ht.2]
    exact hp _ _ (Ico_subset_Icc_self (fraction (stretch_nonneg ht)))
  intro x hx y hy he
  rcases hx.2.eq_or_lt with rfl | hx'
  · rcases hy.2.eq_or_lt with rfl | hy'
    · rfl
    exact (hn y ⟨hy.1,hy'⟩ (he.symm.trans join_one)).elim
  rcases hy.2.eq_or_lt with rfl | hy'
  · exact (hn x ⟨hx.1,hx'⟩ (he.trans join_one)).elim
  rw [join,join,ite_eq_left hx',ite_eq_left hy'] at he
  exact stretch_injective (run_injective hi hsep
    (stretch_nonneg ⟨hx.1,hx'⟩) (stretch_nonneg ⟨hy.1,hy'⟩) he)

lemma join_image (hj : ∀ n, e n 1 = e (n+1) 0) :
    join e p '' Icc 0 1 = insert p (⋃ n, e n '' Icc 0 1) := by
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases ht.2.eq_or_lt with rfl | ht'
    · exact Or.inl join_one
    rw [join,ite_eq_left ht']
    exact Or.inr (mem_iUnion.mpr ⟨_,_,Ico_subset_Icc_self
      (fraction (stretch_nonneg ⟨ht.1,ht'⟩)),rfl⟩)
  · rintro (rfl | hz)
    · exact ⟨1,right_mem_Icc.mpr zero_le_one,join_one⟩
    obtain ⟨n,s,hs,rfl⟩ := mem_iUnion.mp hz
    obtain ⟨t,ht,hx⟩ := stretch_onto (add_nonneg (Nat.cast_nonneg n) hs.1)
    refine ⟨t,Ico_subset_Icc_self ht,?_⟩
    rw [join,ite_eq_left ht.2,hx]
    have h : (n : ℝ) + s ∈ Icc (n : ℝ) (n + 1) :=
      ⟨le_add_of_nonneg_right hs.1,add_le_add_right hs.2 _⟩
    rw [run_piece hj n h]
    simp

variable [MetricSpace X]

/-- The union of consecutive simple arcs with no intersections other
than their designated joins, completed by the common limiting point. -/
theorem exists_arc (hc : ∀ n, ContinuousOn (e n) (Icc 0 1))
    (hi : ∀ n, InjOn (e n) (Icc 0 1)) (hj : ∀ n, e n 1 = e (n+1) 0)
    (hsep : ∀ n m : ℕ, n < m → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      e n s = e m t → m = n+1 ∧ s = 1 ∧ t = 0)
    (hp : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, e n s ≠ p)
    (hu : TendstoUniformlyOn e (fun _ => p) atTop (Icc (0 : ℝ) 1)) :
    ∃ f : ℝ → X, ContinuousOn f (Icc 0 1) ∧ InjOn f (Icc 0 1) ∧
      f 0 = e 0 0 ∧ f 1 = p ∧ f '' Icc 0 1 = insert p (⋃ n, e n '' Icc 0 1) :=
  ⟨join e p,join_continuous hc hj hu,join_injective hi hsep hp,join_zero,join_one,join_image hj⟩

/-- The same parametrization as a bundled injective path. -/
theorem exists_path (hc : ∀ n, ContinuousOn (e n) (Icc 0 1))
    (hi : ∀ n, InjOn (e n) (Icc 0 1)) (hj : ∀ n, e n 1 = e (n+1) 0)
    (hsep : ∀ n m : ℕ, n < m → ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      e n s = e m t → m = n+1 ∧ s = 1 ∧ t = 0)
    (hp : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, e n s ≠ p)
    (hu : TendstoUniformlyOn e (fun _ => p) atTop (Icc (0 : ℝ) 1)) :
    ∃ f : Path (e 0 0) p, Function.Injective f ∧
      range f = insert p (⋃ n, e n '' Icc 0 1) := by
  obtain ⟨f,hf,hfi,hs,ht,him⟩ := exists_arc hc hi hj hsep hp hu
  let g : Path (e 0 0) p := ⟨⟨fun t => f t,hf.domRestrict⟩,hs,ht⟩
  refine ⟨g,fun x y he => Subtype.ext (hfi x.2 y.2 he),?_⟩
  rw [← him]
  ext z
  exact ⟨fun ⟨t,he⟩ => ⟨t,t.2,he⟩,fun ⟨t,ht,he⟩ => ⟨⟨t,ht⟩,he⟩⟩

end Quadrisecants.Escaping
