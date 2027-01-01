import Quadrisecants.Windows

/-!
# Compactness of all contact pairs in a full window

Exclude the opposite open parameter set from each copy of the compact
domain. A coincidence on the chart axis then uses exactly the two
designated visits, in their prescribed order.
-/

namespace Quadrisecants.Windows

open Set Realize

variable {E : Type*} [NormedAddCommGroup E]
variable {h : ℝ → E} {V : Set (ℝ × ℝ)} {T : Set ℝ}

theorem Window.compact_pairs (W : Window h V) (hf : W.mask = OpeningData.Mask.full)
    (hk : W.K ⊆ T) (htwo : ∀ v, {t ∈ T | h t = v}.encard ≤ 2)
    (hv : V ⊆ Matching.pairs h T) : IsCompact V := by
  let K := (W.K \ W.J) ×ˢ (W.K \ W.I)
  have hc : IsCompact K := (W.compact.diff W.oj).prod (W.compact.diff W.oi)
  have hl : ContinuousOn (fun p : ℝ × ℝ => h p.1) K :=
    W.cont.comp continuous_fst.continuousOn (fun _ hp => hp.1.1)
  have hr : ContinuousOn (fun p : ℝ × ℝ => h p.2) K :=
    W.cont.comp continuous_snd.continuousOn (fun _ hp => hp.2.1)
  let U := {p ∈ K | h p.1 = h p.2}
  have hu : IsClosed U := hc.isClosed.isClosed_eq hl hr
  have hus : U ⊆ K := fun _ hp => hp.1
  let axis := range (fun x : Coord => W.φ x Sided.zero)
  have ha : IsClosed axis :=
    (isCompact_range (W.chart.continuous.comp
      (continuous_id.prodMk (continuous_const (y := Sided.zero))))).isClosed
  have heq : V = U ∩ (fun p : ℝ × ℝ => h p.1) ⁻¹' axis := by
    ext p
    constructor
    · intro hp
      obtain ⟨hi,hj,x,_,he⟩ := W.contacts p hp
      have hm : p ∈ K :=
        ⟨⟨W.left hi,W.sep.notMem_of_mem_left hi⟩,⟨W.right hj,W.sep.notMem_of_mem_right hj⟩⟩
      exact ⟨⟨hm,(hv hp).2.2⟩,x,he.symm⟩
    rintro ⟨⟨⟨⟨hs,hj⟩,⟨ht,hi⟩⟩,he⟩,x,hx⟩
    have hpos : 0 < W.mask.val x := by rw [hf]; exact zero_lt_one
    obtain ⟨q,hq,hqs⟩ := (W.axis p.1 hs x hx.symm).2 hpos
    obtain ⟨hqi,hqj,_⟩ := W.contacts q hq
    have hs' := (full_fiber htwo (hv hq) (hk hs) hqs).resolve_right
      (fun e => hj (e.symm ▸ hqj))
    have ht' := (full_fiber htwo (hv hq) (hk ht) (hqs.trans he)).resolve_left
      (fun e => hi (e.symm ▸ hqi))
    exact (Prod.ext hs' ht' : p = q).symm ▸ hq
  rw [heq]
  exact hc.of_isClosed_subset ((hl.mono hus).preimage_isClosed_of_isClosed hu ha)
    (inter_subset_left.trans hus)

end Quadrisecants.Windows
