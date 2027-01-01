import Quadrisecants.CompactPairs

/-! Choose endpoints on each side of a compact component whose images
avoid the entire opposite parameter interval. -/

namespace Quadrisecants.CompactPairs

open Set Matching

variable {Y : Type*} {h : ℝ → Y} {T : Set ℝ} {C : Set (ℝ × ℝ)} {p : ℝ × ℝ}

private theorem projection_gaps {K V : Set (ℝ × ℝ)} {a b : ℝ} {J : Set ℝ}
    (hk : IsCompact K) (ho : IsOpen V) (kv : IsCompact (K ∩ V))
    (hc : C ⊆ K ∩ V) (hne : C.Nonempty) {π : ℝ × ℝ → ℝ}
    (cp : Continuous π) (ip : InjOn π K) (inside : MapsTo π V (Ioo a b))
    (hit : ∀ t ∈ Ioo a b, h t ∈ h '' J → t ∈ π '' K) :
    ∃ l ∈ Ioo a b, ∃ r ∈ Ioo a b, l < r ∧ π '' C ⊆ Ioo l r ∧
      h l ∉ h '' J ∧ h r ∉ h '' J := by
  let U := Ioo a b \ π '' (K ∩ Vᶜ)
  have ou : IsOpen U :=
    isOpen_Ioo.sdiff (((hk.inter_right ho.isClosed_compl).image cp).isClosed)
  have sub {x : ℝ × ℝ} (hx : x ∈ K ∩ V) : π x ∈ U := by
    refine ⟨inside hx.2,?_⟩
    rintro ⟨y,hy,e⟩
    exact hy.2 ((ip hy.1 hx.1 e).symm ▸ hx.2)
  have restrict {t} (ht : t ∈ U) (hm : h t ∈ h '' J) : t ∈ π '' (K ∩ V) := by
    obtain ⟨x,hx,rfl⟩ := hit t ht.1 hm
    exact ⟨x,⟨hx,by_contra fun hn => ht.2 ⟨x,⟨hx,hn⟩,rfl⟩⟩,rfl⟩
  obtain ⟨x,hx,hmin⟩ := kv.exists_isMinOn (hne.mono hc) cp.continuousOn
  obtain ⟨y,hy,hmax⟩ := kv.exists_isMaxOn (hne.mono hc) cp.continuousOn
  obtain ⟨l,hl,hL⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (sub hx)))
  obtain ⟨r,hr,hR⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ou.mem_nhds (sub hy)))
  have lu := hL (left_mem_Icc.mpr hl.le)
  have ru := hR (right_mem_Icc.mpr hr.le)
  refine ⟨l,lu.1,r,ru.1,(hl.trans_le (hmin hy)).trans hr,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact ⟨hl.trans_le (hmin (hc hz)),(hmax (hc hz)).trans_lt hr⟩
  · intro hm
    obtain ⟨z,hz,he⟩ := restrict lu hm
    exact hl.not_ge ((hmin hz).trans he.le)
  · intro hm
    obtain ⟨z,hz,he⟩ := restrict ru hm
    exact hr.not_ge (he.ge.trans (hmax hz))

variable [TopologicalSpace Y] [T2Space Y]

theorem Windows.cross_gaps (w : Windows T C) (hh : ContinuousOn h T)
    (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hp : p ∈ pairs h T) (he : C = connectedComponentIn (pairs h T) p) :
    (∃ l ∈ Ioo w.a w.b, ∃ r ∈ Ioo w.a w.b, l < r ∧ Prod.fst '' C ⊆ Ioo l r ∧
      h l ∉ h '' Icc w.c w.d ∧ h r ∉ h '' Icc w.c w.d) ∧
    (∃ l ∈ Ioo w.c w.d, ∃ r ∈ Ioo w.c w.d, l < r ∧ Prod.snd '' C ⊆ Ioo l r ∧
      h l ∉ h '' Icc w.a w.b ∧ h r ∉ h '' Icc w.a w.b) := by
  have hC : p ∈ C := he ▸ mem_connectedComponentIn hp
  have hs : C ⊆ pairs h T := he ▸ connectedComponentIn_subset _ _
  have hc := w.subset_cross hs
  have hk := w.compact_cross hh
  have eq := w.cross_component hp he
  obtain ⟨V,ho,hv,hi,kv⟩ := compact_trace hk (hc hC)
    (isOpen_Ioo.prod isOpen_Ioo) (eq.symm.subset.trans w.inside)
  have sub := subset_inter hc (eq.subset.trans hv)
  obtain ⟨h₁,h₂,_⟩ := pair_projections htwo (show w.cross h ⊆ pairs h T from inter_subset_left)
  constructor
  · apply projection_gaps hk ho kv sub ⟨p,hC⟩ continuous_fst h₁ (fun _ hz => (hi hz).1)
    rintro t ht ⟨s,hs',heq⟩
    refine ⟨(t,s),?_,rfl⟩
    rw [w.cross_eq]
    exact ⟨⟨Ioo_subset_Icc_self ht,hs'⟩,heq.symm⟩
  · apply projection_gaps hk ho kv sub ⟨p,hC⟩ continuous_snd h₂ (fun _ hz => (hi hz).2)
    rintro t ht ⟨s,hs',heq⟩
    refine ⟨(s,t),?_,rfl⟩
    rw [w.cross_eq]
    exact ⟨⟨hs',Ioo_subset_Icc_self ht⟩,heq⟩

end Quadrisecants.CompactPairs
