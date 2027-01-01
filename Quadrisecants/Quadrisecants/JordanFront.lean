import Quadrisecants.FacePathJoin
import Mathlib.Tactic.Linarith

/-! Every point of a simple closed curve lies in the closure of both
members of any separation of its complement. -/

namespace Quadrisecants.Jordan

open Set
open scoped unitInterval

variable {S : Type*} [TopologicalSpace S] {a b : S} (p q : Path a b)

/-- On the interval from `-t` to `2-t`, walk once around the curve, starting
and finishing at `p t`. The middle unit interval traverses `q`. -/
private noncomputable def walk (x : ℝ) : S :=
  if x < 0 then p.extend (-x) else if x ≤ 1 then q.extend x else p.extend (2 - x)

private theorem walk_cont : Continuous (walk p q) := by
  unfold walk
  apply continuous_if
  · intro x hx
    have h : x = 0 := frontier_lt_subset_eq continuous_id continuous_const hx
    simp [h]
  · exact (p.continuous_extend.comp continuous_neg).continuousOn
  · apply Continuous.continuousOn
    apply continuous_if
    · intro x hx
      have h : x = 1 := frontier_Iic_subset 1 hx
      norm_num [h]
    · exact q.continuous_extend.continuousOn
    · exact (p.continuous_extend.comp (continuous_const.sub continuous_id)).continuousOn

private theorem walk_mid (s : I) : walk p q s = q s := by
  simp only [walk, ite_eq_right (not_lt.mpr s.property.1), ite_eq_left s.property.2,
    q.extend_extends']

private theorem walk_left (s : I) : walk p q (-s.val) = p s := by
  rcases s.property.1.eq_or_lt with he | hs
  · have h : s = 0 := Subtype.ext he.symm
    simp [h, walk]
  simp only [walk, ite_eq_left (neg_neg_of_pos hs), neg_neg, p.extend_extends']

private theorem walk_right (s : I) : walk p q (2 - s.val) = p s := by
  rcases s.property.2.eq_or_lt with he | hs
  · have h : s = 1 := Subtype.ext he
    norm_num [h, walk]
  have h1 : 1 < 2 - s.val := by linarith
  simp only [walk, ite_eq_right (not_lt.mpr (zero_le_one.trans h1.le)), ite_eq_right h1.not_ge,
    sub_sub_cancel, p.extend_extends']

private theorem walk_cover (t : I) :
    range p ∪ range q ⊆ walk p q '' Icc (-t.val) (2 - t.val) := by
  have ht := t.property.2
  have ht' := t.property.1
  rintro _ (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · have hs := s.property.1
    have hs' := s.property.2
    rcases le_total s.val t.val with h | h
    · exact ⟨-s.val, ⟨by linarith, by linarith⟩, walk_left p q s⟩
    · exact ⟨2 - s.val, ⟨by linarith, by linarith⟩, walk_right p q s⟩
  · have hs := s.property.1
    have hs' := s.property.2
    exact ⟨s.val, ⟨by linarith, by linarith⟩, walk_mid p q s⟩

private theorem walk_inj (ip : Function.Injective p) (iq : Function.Injective q)
    (meet : range p ∩ range q = {a, b}) (t : I) :
    InjOn (walk p q) (Ioo (-t.val) (2 - t.val)) := by
  have hcases (x : ℝ) (hx : x ∈ Ioo (-t.val) (2 - t.val)) :
      (∃ s : I, 0 < s.val ∧ s.val < 1 ∧
        ((s.val < t.val ∧ x = -s.val) ∨ (t.val < s.val ∧ x = 2 - s.val)) ∧
        walk p q x = p s) ∨ (∃ s : I, x = s.val ∧ walk p q x = q s) := by
    have ht := t.property.2
    have ht' := t.property.1
    obtain ⟨hl, hr⟩ := hx
    by_cases hx0 : x < 0
    · let s : I := ⟨-x, by constructor <;> linarith⟩
      have he : x = -s.val := (neg_neg x).symm
      exact Or.inl ⟨s, by change 0 < -x; linarith, by change -x < 1; linarith,
        Or.inl ⟨by change -x < t.val; linarith, he⟩, (congrArg (walk p q) he).trans (walk_left p q s)⟩
    by_cases hx1 : x ≤ 1
    · let s : I := ⟨x, le_of_not_gt hx0, hx1⟩
      exact Or.inr ⟨s, rfl, walk_mid p q s⟩
    let s : I := ⟨2 - x, by constructor <;> linarith⟩
    have he : x = 2 - s.val := (sub_sub_cancel 2 x).symm
    exact Or.inl ⟨s, by change 0 < 2 - x; linarith, by change 2 - x < 1; linarith,
      Or.inr ⟨by change t.val < 2 - x; linarith, he⟩, (congrArg (walk p q) he).trans (walk_right p q s)⟩
  have apart (s r : I) (hs : 0 < s.val) (hs' : s.val < 1) : p s ≠ q r := by
    intro he
    have h : p s ∈ range p ∩ range q := ⟨⟨s, rfl⟩, r, he.symm⟩
    rw [meet] at h
    rcases h with h | h
    · exact hs.ne' (congrArg Subtype.val (ip (h.trans p.source.symm)))
    · exact hs'.ne (congrArg Subtype.val (ip ((show p s = b from h).trans p.target.symm)))
  intro x hx y hy he
  rcases hcases x hx with ⟨s, hs, hs', sx, ex⟩ | ⟨s, sx, ex⟩ <;>
    rcases hcases y hy with ⟨r, hr, hr', ry, ey⟩ | ⟨r, ry, ey⟩ <;>
      rw [ex, ey] at he
  · obtain rfl := ip he
    rcases sx with ⟨h, hx⟩ | ⟨h, hx⟩ <;> rcases ry with ⟨h', hy⟩ | ⟨h', hy⟩ <;> linarith
  · exact (apart s r hs hs' he).elim
  · exact (apart r s hr hr' he.symm).elim
  · exact sx.trans ((congrArg Subtype.val (iq he)).trans ry.symm)

variable [T2Space S] [CompactSpace S]

private theorem left_side (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (ip : Function.Injective p) (iq : Function.Injective q)
    (meet : range p ∩ range q = {a, b}) {U V : Set S} (hu : IsOpen U) (hv : IsOpen V)
    (nu : U.Nonempty) (nv : V.Nonempty) (dis : Disjoint U V)
    (cov : U ∪ V = (range p ∪ range q)ᶜ) : range p ⊆ closure U := by
  rintro _ ⟨t, rfl⟩
  by_contra ht
  have out (x : S) (hx : x ∈ V) : x ∉ closure U := by
    intro h
    obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp h V hv hx
    exact disjoint_left.mp dis hy' hy
  let K := closure U \ U
  have hk : IsClosed K := isClosed_closure.sdiff hu
  have hcurve : K ⊆ range p ∪ range q := by
    intro x hx
    by_contra h
    have hmem : x ∈ U ∪ V := cov.symm ▸ (show x ∈ (range p ∪ range q)ᶜ from h)
    exact hmem.elim hx.2 (fun h' => out x h' hx.1)
  -- The interval endpoints map to the missing point, so restriction to
  -- parameters on the frontier is compact and injective.
  let A := Icc (-t.val) (2 - t.val) ∩ walk p q ⁻¹' K
  have ha : IsCompact A := isCompact_Icc.inter_right (hk.preimage (walk_cont p q))
  have hi : A ⊆ Ioo (-t.val) (2 - t.val) := by
    rintro x ⟨⟨hl, hr⟩, hx⟩
    have hn : walk p q x ≠ p t := fun h => ht (h ▸ (show walk p q x ∈ closure U from hx.1))
    exact ⟨hl.lt_of_ne (fun h => hn ((congrArg (walk p q) h.symm).trans (walk_left p q t))),
      hr.lt_of_ne (fun h => hn ((congrArg (walk p q) h).trans (walk_right p q t)))⟩
  have he : walk p q '' A = K := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx.2
    intro x hx
    obtain ⟨s, hs, rfl⟩ := walk_cover p q t (hcurve hx)
    exact ⟨s, ⟨hs, hx⟩, rfl⟩
  obtain ⟨u, hu'⟩ := nu
  obtain ⟨v, hv'⟩ := nv
  have hju : u ∉ K := fun h => h.2 hu'
  have hjv : v ∉ K := fun h => out v hv' h.1
  obtain ⟨γ, hγ⟩ := Face.joined_compl charts hk.isCompact ha (walk p q)
    (walk_cont p q).continuousOn ((walk_inj p q ip iq meet t).mono hi) he hju hjv
  have hcov : range γ ⊆ U ∪ (closure U)ᶜ := by
    rintro _ ⟨s, rfl⟩
    by_cases h : γ s ∈ U
    · exact Or.inl h
    exact Or.inr (fun hs => hγ s ⟨hs, h⟩)
  obtain ⟨x, _, hx, hx'⟩ := isPreconnected_range γ.continuous _ _ hu
    isClosed_closure.isOpen_compl hcov ⟨u, γ.source_mem_range, hu'⟩
    ⟨v, γ.target_mem_range, out v hv'⟩
  exact hx' (subset_closure hx)

theorem both_front (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    {a b : S} (p q : Path a b) (ip : Function.Injective p) (iq : Function.Injective q)
    (meet : range p ∩ range q = {a, b}) {U V : Set S} (hu : IsOpen U) (hv : IsOpen V)
    (nu : U.Nonempty) (nv : V.Nonempty) (dis : Disjoint U V)
    (cov : U ∪ V = (range p ∪ range q)ᶜ) :
    range p ∪ range q ⊆ closure U ∩ closure V := by
  have rev : range q ∩ range p = {a, b} := (inter_comm _ _).trans meet
  have cov' : U ∪ V = (range q ∪ range p)ᶜ := by rw [cov, union_comm (range p)]
  exact subset_inter
    (union_subset (left_side p q charts ip iq meet hu hv nu nv dis cov)
      (left_side q p charts iq ip rev hu hv nu nv dis cov'))
    (union_subset (left_side p q charts ip iq meet hv hu nv nu dis.symm ((union_comm _ _).trans cov))
      (left_side q p charts iq ip rev hv hu nv nu dis.symm ((union_comm _ _).trans cov')))

end Quadrisecants.Jordan
