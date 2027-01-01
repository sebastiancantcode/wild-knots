import Quadrisecants.JordanMove
import Quadrisecants.JordanPhase

/-!
# Two paths with only endpoints in common separate a two-sphere

Take the chart with the common endpoints at zero and infinity.
Each path provides a branch of angle off that path. On a connected
overlap the branches could be matched by one constant, giving a
forbidden angle on the whole punctured plane.
-/

namespace Quadrisecants.Jordan

open Set

variable {S : Type*} [TopologicalSpace S] {v w : S}

lemma mid_time : ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 := by
  obtain ⟨t,h₀,h₁⟩ := exists_between (show (0 : ℝ) < 1 by norm_num)
  exact ⟨⟨t,h₀.le,h₁.le⟩,fun h => h₀.ne' (congrArg Subtype.val h),
    fun h => h₁.ne (congrArg Subtype.val h)⟩

lemma other (p q : Path v w) (ip : Function.Injective p)
    (meet : range p ∩ range q = {v,w}) :
    ∃ x ∈ range p, x ∉ range q := by
  obtain ⟨t,h₀,h₁⟩ := mid_time
  refine ⟨p t,⟨t,rfl⟩,?_⟩
  intro h
  rcases meet.subset ⟨⟨t,rfl⟩,h⟩ with h|h
  · exact h₀ (ip (h.trans p.source.symm))
  · exact h₁ (ip ((show p t = w from h).trans p.target.symm))

lemma open_split {K : Set S} (ho : IsOpen K) (h : ¬ IsPreconnected K) :
    ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = K := by
  unfold IsPreconnected at h
  simp only [not_forall] at h
  obtain ⟨A,B,ha,hb,cov,na,nb,nd⟩ := h
  refine ⟨K ∩ A,K ∩ B,ho.inter ha,ho.inter hb,na,nb,?_,?_⟩
  · exact disjoint_left.mpr fun x hx hy => nd ⟨x,hx.1,hx.2,hy.2⟩
  · rw [← inter_union_distrib_left,inter_eq_self_of_subset_left cov]

variable [CompactSpace S] [T2Space S]

theorem split (charts : ∀ o : S, Nonempty (({o}ᶜ : Set S) ≃ₜ ℂ))
    (p q : Path v w) (ip : Function.Injective p) (iq : Function.Injective q)
    (meet : range p ∩ range q = {v,w}) :
    ∃ U V : Set S, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = (range p ∪ range q)ᶜ := by
  classical
  have hvw : v ≠ w := fun h =>
    zero_ne_one (ip (p.source.trans (h.trans p.target.symm)))
  obtain ⟨d⟩ := charts w
  let e := d.trans (Homeomorph.addRight (-d ⟨v,hvw⟩))
  have he : e ⟨v,hvw⟩ = 0 := add_neg_cancel _
  let σ : S → ℂ := fun x => if h : x ≠ w then e ⟨x,h⟩ else 0
  have hs (x) (h : x ≠ w) : σ x = e ⟨x,h⟩ := dite_eq_left h
  obtain ⟨x,_,hx⟩ := other q p iq ((inter_comm _ _).trans meet)
  obtain ⟨y,_,hy⟩ := other p q ip meet
  obtain ⟨f,cf,hf⟩ := cut_lift hvw e he σ hs p x hx
  obtain ⟨g,cg,hg⟩ := cut_lift hvw e he σ hs q y hy
  have cp := (isCompact_range p.continuous).isClosed
  have cq := (isCompact_range q.continuous).isClosed
  exact open_split (cp.union cq).isOpen_compl
    (split_of_lifts hvw e he σ hs cp cq meet cf hf cg hg)

end Quadrisecants.Jordan
