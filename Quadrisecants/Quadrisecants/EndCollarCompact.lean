import Mathlib.Topology.UnitInterval

/-!
# A thin collar about a compact deleted set

Compactness supplies a uniform height avoiding the prescribed compact
obstruction. Deleting the part above that height from a neighborhood
of the missing set leaves an open neighborhood with compact complement.
-/

namespace Quadrisecants.EndCollar
open Set Metric unitInterval
noncomputable section

variable {N P : Type*} [TopologicalSpace N] [TopologicalSpace P]
    [T2Space N] [CompactSpace P] {c : C(P × I,N)} {Λ D : Set N}

theorem thin (hd : IsCompact D) (bottom : ∀ z : P, c (z,0) ∉ D) :
    ∃ h : I, 0 < h ∧ ∀ q : P × I, q.2 ≤ h → c q ∉ D := by
  have incl : (univ : Set P) ×ˢ ({0} : Set I) ⊆ c ⁻¹' Dᶜ := by
    rintro ⟨z,s⟩ ⟨_,hs⟩
    change s = 0 at hs
    subst s
    exact bottom z
  obtain ⟨U,V,_,ov,hu,hv,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hd.isClosed.isOpen_compl.preimage c.continuous) incl
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ov 0 (hv (mem_singleton _))
  obtain ⟨t,ht,lt⟩ := exists_between (lt_min hr zero_lt_one)
  refine ⟨⟨t,ht.le,(lt_min_iff.mp lt).2.le⟩,ht,fun q hq => h ⟨hu (mem_univ _),sub ?_⟩⟩
  change dist (q.2 : ℝ) 0 < r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg q.2.property.1]
  exact (show (q.2 : ℝ) ≤ t from hq).trans_lt (lt_min_iff.mp lt).1

theorem neighborhood (near : Λ ⊆ interior (range c))
    (free : ∀ q : P × I, 0 < q.2 → c q ∉ Λ) {h : I} (hh : 0 < h) :
    ∃ V : Set N, IsOpen V ∧ Λ ⊆ V ∧ ∀ x ∈ V, ∃ q : P × I, q.2 ≤ h ∧ c q = x := by
  let top := {q : P × I | h ≤ q.2}
  have ctop : IsClosed (c '' top) :=
    ((isClosed_le continuous_const continuous_snd).isCompact.image c.continuous).isClosed
  refine ⟨interior (range c) \ c '' top,isOpen_interior.sdiff ctop,?_,?_⟩
  · refine fun x hx => ⟨near hx,?_⟩
    rintro ⟨q,hq,rfl⟩
    exact free q (hh.trans_le hq) hx
  · rintro x ⟨hx,hx'⟩
    obtain ⟨q,rfl⟩ := interior_subset hx
    exact ⟨q,le_of_not_gt (fun hq => hx' ⟨q,hq.le,rfl⟩),rfl⟩

omit [T2Space N] in
theorem compact_outside [CompactSpace N] {V : Set N} (op : IsOpen V) (sub : Λ ⊆ V) :
    IsCompact ((Subtype.val : ↥Λᶜ → N) ⁻¹' Vᶜ) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff,Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right (compl_subset_compl.mpr sub)]
  exact op.isClosed_compl.isCompact

end
end Quadrisecants.EndCollar
