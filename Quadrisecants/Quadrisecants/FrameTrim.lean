import Quadrisecants.Frame

namespace Quadrisecants.Face

open Set

/-- The contact times on the second path form a compact set missing both
endpoints. Choose a strictly smaller interval with every contact inside. -/
theorem trim_second {S : Type*} [TopologicalSpace S] [T2Space S]
    {k : ℝ → S} {T : Set ℝ} {C : Set (ℝ × ℝ)} (F : Frame k T C)
    (hc : ContinuousOn k T) (hC : C ⊆ Matching.pairs k T) (hne : C.Nonempty) :
    ∃ u v : ℝ, F.c < u ∧ u < v ∧ v < F.d ∧
      ∀ t ∈ Icc F.c F.d, k t ∈ k '' Icc F.a F.b → t ∈ Ioo u v := by
  let P := Icc F.c F.d ∩ k ⁻¹' (k '' Icc F.a F.b)
  have hclosed := (isCompact_Icc.image_of_continuousOn (hc.mono F.left)).isClosed
  have hp : IsCompact P := isCompact_Icc.of_isClosed_subset
    ((hc.mono F.right).preimage_isClosed_of_isClosed isClosed_Icc hclosed) inter_subset_left
  have hnp : P.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨hl, hr⟩ := F.covers q hq
    exact ⟨q.2, Ioo_subset_Icc_self hr, q.1, Ioo_subset_Icc_self hl, (hC hq).2.2⟩
  have miss (t : ℝ) (ht : t ∈ P) : k t ∉ F.K :=
    disjoint_left.mp F.miss ⟨ht.2, t, ht.1, rfl⟩
  obtain ⟨x, hx⟩ := hp.exists_isLeast hnp
  obtain ⟨y, hy⟩ := hp.exists_isGreatest hnp
  have hx' : F.c < x := hx.1.1.1.lt_of_ne fun h => miss x hx.1 (h ▸ F.ec)
  have hy' : y < F.d := hy.1.1.2.lt_of_ne fun h => miss y hy.1 (h.symm ▸ F.ed)
  obtain ⟨u, hcu, hux⟩ := exists_between hx'
  obtain ⟨v, hyv, hvd⟩ := exists_between hy'
  refine ⟨u, v, hcu, (hux.trans_le (hx.2 hy.1)).trans hyv, hvd, ?_⟩
  intro t ht he
  exact ⟨hux.trans_le (hx.2 ⟨ht, he⟩), (hy.2 ⟨ht, he⟩).trans_lt hyv⟩

end Quadrisecants.Face
