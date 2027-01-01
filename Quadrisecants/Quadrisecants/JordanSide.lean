import Quadrisecants.JordanSplit
import Quadrisecants.JordanFront

/-!
# One side clear of a connected obstacle

Only separation with full common frontier is needed. Neither connectedness
of both sides nor an ambient Schoenflies extension is required.
-/

namespace Quadrisecants.Jordan

open Set

variable {S : Type*} [TopologicalSpace S] {P D C E : Set S}

/-- Clopen relative to the complement of C, and every point of C is
approached from inside. -/
structure Side (D C : Set S) : Prop where
  opened : IsOpen D
  outside : D ⊆ Cᶜ
  approached : C ⊆ closure D
  front : closure D ⊆ D ∪ C

theorem side_of_partition (hd : IsOpen D) (he : IsOpen E)
    (dis : Disjoint D E) (cov : D ∪ E = Cᶜ) (h : C ⊆ closure D) :
    Side D C := by
  refine ⟨hd,subset_union_left.trans cov.subset,h,?_⟩
  intro z hz
  by_cases hc : z ∈ C
  · exact .inr hc
  have m : z ∈ D ∪ E := cov.symm.subset hc
  have sub : D ⊆ Eᶜ := fun _ a => disjoint_left.mp dis a
  exact .inl (m.resolve_right (closure_minimal sub he.isClosed_compl hz))

theorem Side.contain (h : Side D C) {L : Set S} (hl : IsPreconnected L)
    (hm : L ⊆ Cᶜ) (hn : (L ∩ D).Nonempty) : L ⊆ D := by
  intro x hx
  by_contra notin
  have hv : x ∉ closure D := fun h' => (h.front h').elim notin (hm hx)
  have hcov : L ⊆ D ∪ (closure D)ᶜ := by
    intro y hy
    by_cases m : y ∈ closure D
    · exact .inl ((h.front m).resolve_right (hm hy))
    · exact .inr m
  obtain ⟨z,_,hz,hz'⟩ := hl _ _ h.opened isClosed_closure.isOpen_compl hcov hn ⟨x,hx,hv⟩
  exact hz' (subset_closure hz)

variable [CompactSpace S] [T2Space S]
  {v w : S}

theorem free_side (charts : ∀ o : S, Nonempty (({o}ᶜ : Set S) ≃ₜ ℂ))
    (p q : Path v w) (ip : Function.Injective p) (iq : Function.Injective q)
    (meet : range p ∩ range q = {v,w}) (hP : IsPreconnected (P \ (range p ∪ range q))) :
    ∃ D : Set S, Side D (range p ∪ range q) ∧ Disjoint D P := by
  obtain ⟨U,V,hu,hv,nu,nv,dis,cov⟩ := split charts p q ip iq meet
  have f := both_front charts p q ip iq meet hu hv nu nv dis cov
  have h₁ := side_of_partition hu hv dis cov (f.trans inter_subset_left)
  have h₂ := side_of_partition hv hu dis.symm ((union_comm _ _).trans cov)
    (f.trans inter_subset_right)
  by_cases h : Disjoint U P
  · exact ⟨U,h₁,h⟩
  obtain ⟨x,hx,hxp⟩ := not_disjoint_iff.mp h
  have sub := h₁.contain hP (fun _ h => h.2) ⟨x,⟨hxp,h₁.outside hx⟩,hx⟩
  exact ⟨V,h₂,disjoint_left.mpr fun _ hV hP' =>
    disjoint_left.mp dis (sub ⟨hP',h₂.outside hV⟩) hV⟩

theorem trace (charts : ∀ o : S, Nonempty (({o}ᶜ : Set S) ≃ₜ ℂ))
    (p q : Path v w) (ip : Function.Injective p) (iq : Function.Injective q)
    (meet : range p ∩ range q = {v,w}) (hP : IsPreconnected (P \ (range p ∪ range q)))
    {W : Set S} (hw : IsOpen W) (hf : closure W ⊆ W ∪ P)
    (hn : ((range p ∪ range q) ∩ W).Nonempty) :
    range p ∪ range q ⊆ closure W := by
  obtain ⟨D,h,dis⟩ := free_side charts p q ip iq meet hP
  obtain ⟨z,hz,hzw⟩ := hn
  have n := mem_closure_iff.mp (h.approached hz) W hw hzw
  intro t ht
  by_contra htw
  obtain ⟨x,hx,hxd⟩ := mem_closure_iff.mp (h.approached ht) _ isClosed_closure.isOpen_compl htw
  let G := W ∩ D
  have hg := hw.inter h.opened
  have nc : IsClosed (range p ∪ range q) :=
    (isCompact_range p.continuous).isClosed.union (isCompact_range q.continuous).isClosed
  let V := (closure G)ᶜ ∩ (range p ∪ range q)ᶜ
  have nv : V.Nonempty :=
    ⟨x,fun h' => hx (closure_mono (show G ⊆ W from inter_subset_left) h'),h.outside hxd⟩
  have hv : IsOpen V := isClosed_closure.isOpen_compl.inter nc.isOpen_compl
  have dv : Disjoint G V := disjoint_left.mpr fun _ hm hv' => hv'.1 (subset_closure hm)
  have cov : G ∪ V = (range p ∪ range q)ᶜ := by
    refine Subset.antisymm (union_subset (inter_subset_right.trans h.outside) inter_subset_right) ?_
    intro y hy
    by_cases m : y ∈ closure G
    · have d := (h.front (closure_mono (show G ⊆ D from inter_subset_right) m)).resolve_right hy
      exact .inl ⟨(hf (closure_mono inter_subset_left m)).resolve_right
        (disjoint_left.mp dis d),d⟩
    · exact .inr ⟨m,hy⟩
  have f := both_front charts p q ip iq meet hg hv n nv dv cov
  exact htw (closure_mono inter_subset_left (f ht).1)

end Quadrisecants.Jordan
