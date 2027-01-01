import Quadrisecants.Windows
import Quadrisecants.EndsOfPairs

/-! Transport a window through a homeomorphism that agrees with the new
path on compact pieces away from the removed contacts. -/

namespace Quadrisecants.Transport

open Set Realize EndsOfPairs

variable {E : Type*} [NormedAddCommGroup E]

private theorem move_chart {φ : Coord → Coord → E} (hc : Cone.Chart φ)
    (H : E ≃ₜ E) (hn : ∀ v, ‖H v‖ = ‖v‖) :
    Cone.Chart (fun x y => H (φ x y)) where
  unit x y := (hn _).trans (hc.unit x y)
  continuous := H.continuous.comp hc.continuous
  injective := H.injective.comp hc.injective
  inside x y hx hy := by
    obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hc.inside x y hx hy)
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨H.symm ⁻¹' U,?_,?_⟩
    · apply H.symm.continuous.continuousAt.preimage_mem_nhds
      rwa [H.symm_apply_apply]
    rintro v ⟨hv,hv'⟩
    have hs : H.symm v ∈ Metric.sphere (0:E) 1 := by
      rw [mem_sphere_zero_iff_norm, ← hn, H.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.mp hv'
    obtain ⟨p,hp⟩ := hsub ⟨hv,hs⟩
    exact ⟨p,(congrArg H hp).trans (H.apply_symm_apply _)⟩

variable {h f : ℝ → E} {V D : Set (ℝ × ℝ)} {T : Set ℝ}

theorem transport (W : Windows.Window h V) (hd : IsCompact D) (hr : IsCompact (V \ D))
    (hk : W.K ⊆ T) (hdis : Disjoint (used (V \ D)) (used D))
    (hsat : ∀ q ∈ D, ∀ t ∈ T, h q.1 = h t → t ∈ used D)
    (hproxy : ∀ K ⊆ T, IsCompact K → Disjoint K (used D) →
      ∃ H : E ≃ₜ E, (∀ v, ‖H v‖ = ‖v‖) ∧ ∀ t ∈ K, H (h t) = f t) :
    ∃ W' : Windows.Window f (V \ D), W'.K ⊆ T ∧ W'.mask = W.mask := by
  have closed {S : Set (ℝ × ℝ)} (hs : IsCompact S) : IsClosed (used S) :=
    ((hs.image continuous_fst).union (hs.image continuous_snd)).isClosed
  obtain ⟨N,ho,hN,hcl⟩ := normal_exists_closure_subset (closed hr)
    (closed hd).isOpen_compl (disjoint_left.mp hdis)
  let K := W.K ∩ closure N
  have hK : K ⊆ T := inter_subset_left.trans hk
  have hc : IsCompact K := W.compact.inter_right isClosed_closure
  have hdK : Disjoint K (used D) := disjoint_left.mpr fun _ ht => hcl ht.2
  obtain ⟨H,hn,he⟩ := hproxy K hK hc hdK
  have hI : W.I ∩ N ⊆ K := fun _ ht => ⟨W.left ht.1,subset_closure ht.2⟩
  have hJ : W.J ∩ N ⊆ K := fun _ ht => ⟨W.right ht.1,subset_closure ht.2⟩
  have first (q) (hq : q ∈ V \ D) : q.1 ∈ W.I ∩ N :=
    ⟨(W.contacts q hq.1).1,hN (Or.inl ⟨q,hq,rfl⟩)⟩
  have eq {t} (ht : t ∈ K) {v} (hv : f t = H v) : h t = v :=
    H.injective ((he t ht).trans hv)
  refine ⟨{
    φ := fun x y => H (W.φ x y)
    chart := move_chart W.chart H hn
    K := K
    compact := hc
    cont := (H.continuous.comp_continuousOn (W.cont.mono inter_subset_left)).congr
      (fun t ht => (he t ht).symm)
    mask := W.mask
    I := W.I ∩ N
    J := W.J ∩ N
    oi := W.oi.inter ho
    oj := W.oj.inter ho
    sep := W.sep.mono inter_subset_left inter_subset_left
    left := hI
    right := hJ
    up := fun t ht x y hxy => W.up t ht.1 x y (eq (hI ht) hxy)
    down := fun t ht x y hxy => W.down t ht.1 x y (eq (hJ ht) hxy)
    axis := ?_
    contacts := ?_ },hK,rfl⟩
  · intro t ht x hx
    obtain ⟨hbound,haxis⟩ := W.axis t ht.1 x (eq ht hx)
    refine ⟨hbound,?_⟩
    intro hm
    obtain ⟨q,hq,hqt⟩ := haxis hm
    have hq' : q ∈ V \ D := ⟨hq,fun hqd => hcl ht.2 (hsat q hqd t (hK ht) hqt)⟩
    refine ⟨q,hq',?_⟩
    rw [← he _ (hI (first q hq')),hqt,he t ht]
  · intro q hq
    obtain ⟨_,hj,x,hx,hqφ⟩ := W.contacts q hq.1
    refine ⟨first q hq,⟨hj,hN (Or.inr ⟨q,hq,rfl⟩)⟩,x,hx,?_⟩
    rw [← he _ (hI (first q hq)),hqφ]

end Quadrisecants.Transport
