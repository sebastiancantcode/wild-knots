import Quadrisecants.Frame

/-! Deleting a connected subset of the common image leaves the first
path attached to the rest of the frame through its two ends. -/

namespace Quadrisecants.Face

open Set Matching

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  {k : ℝ → S} {T : Set ℝ} {C : Set (ℝ × ℝ)} (F : Frame k T C)

/-- Each common value has a unique visit on the first path. Splitting the
path at an intermediate time gives a closed cover of the connected set,
so this time must also map into the set. -/
theorem Frame.ordConnected_preimage (hc : ContinuousOn k T)
    (htwo : ∀ z, {s ∈ T | k s = z}.encard ≤ 2)
    {L : Set S} (hL : IsPreconnected L)
    (hsub : L ⊆ k '' Icc F.a F.b ∩ k '' Icc F.c F.d) :
    OrdConnected (Icc F.a F.b ∩ k ⁻¹' L) := by
  constructor
  intro s hs t ht x hx
  have ha := hs.1.1.trans hx.1
  have hb := hx.2.trans ht.1.2
  have il : Icc F.a x ⊆ Icc F.a F.b := Icc_subset_Icc_right hb
  have ir : Icc x F.b ⊆ Icc F.a F.b := Icc_subset_Icc_left ha
  have cover : L ⊆ k '' Icc F.a x ∪ k '' Icc x F.b := by
    rw [← image_union,Icc_union_Icc_eq_Icc ha hb]
    exact hsub.trans inter_subset_left
  obtain ⟨z,hz,⟨l,hl,el⟩,⟨r,hr,er⟩⟩ := isPreconnected_closed_iff.mp hL _ _
    (isCompact_Icc.image_of_continuousOn (hc.mono (il.trans F.left))).isClosed
    (isCompact_Icc.image_of_continuousOn (hc.mono (ir.trans F.left))).isClosed
    cover ⟨k s,hs.2,s,⟨hs.1.1,hx.1⟩,rfl⟩ ⟨k t,ht.2,t,⟨hx.2,ht.1.2⟩,rfl⟩
  obtain ⟨u,hu,eu⟩ := (hsub hz).2
  have pair {w} (hw : w ∈ Icc F.a F.b) (ew : k w = z) : (w,u) ∈ pairs k T :=
    ⟨⟨F.left hw,F.right hu⟩,(hw.2.trans_lt F.bc).trans_le hu.1,ew.trans eu.symm⟩
  have eq := unique_pair htwo (pair (il hl) el) (pair (ir hr) er) (el.trans er.symm)
  have hxl : x = l := le_antisymm (hr.1.trans (Prod.mk.inj eq).1.ge) hl.2
  refine ⟨⟨ha,hb⟩,?_⟩
  change k x ∈ L
  rwa [hxl,el]

theorem Frame.no_cut_set (hc : ContinuousOn k T)
    (htwo : ∀ z, {s ∈ T | k s = z}.encard ≤ 2)
    {L : Set S} (hL : IsPreconnected L)
    (hsub : L ⊆ k '' Icc F.a F.b ∩ k '' Icc F.c F.d) :
    IsPreconnected ((k '' Icc F.a F.b ∪ F.K) \ L) := by
  have ho := F.ordConnected_preimage hc htwo hL hsub
  have hK : IsPreconnected F.K := by
    obtain ⟨_,_,p,he⟩ := F.path
    rw [← he]
    exact isPreconnected_range p.continuous
  have subK : F.K ⊆ (k '' Icc F.a F.b ∪ F.K) \ L := fun _ hz =>
    ⟨Or.inr hz,fun hl => disjoint_left.mp F.miss (hsub hl) hz⟩
  apply isPreconnected_of_forall (k F.a)
  rintro z ⟨(⟨t,ht,rfl⟩ | hz),hn⟩
  · have tail : Disjoint (k '' Icc F.a t) L ∨ Disjoint (k '' Icc t F.b) L := by
      by_contra! h
      obtain ⟨_,⟨x,hx,rfl⟩,ex⟩ := not_disjoint_iff.mp h.1
      obtain ⟨_,⟨y,hy,rfl⟩,ey⟩ := not_disjoint_iff.mp h.2
      exact hn (ho.out ⟨⟨hx.1,hx.2.trans ht.2⟩,ex⟩ ⟨⟨ht.1.trans hy.1,hy.2⟩,ey⟩
        (show t ∈ Icc x y from ⟨hx.2,hy.1⟩)).2
    rcases tail with hl | hr
    · have sub : Icc F.a t ⊆ Icc F.a F.b := Icc_subset_Icc_right ht.2
      refine ⟨F.K ∪ k '' Icc F.a t,union_subset subK ?_,Or.inl F.ea,
        Or.inr (mem_image_of_mem k (right_mem_Icc.mpr ht.1)),?_⟩
      · exact fun _ h => ⟨Or.inl (image_mono sub h),disjoint_left.mp hl h⟩
      exact hK.union _ F.ea (mem_image_of_mem k (left_mem_Icc.mpr ht.1))
        (isPreconnected_Icc.image k (hc.mono (sub.trans F.left)))
    · have sub : Icc t F.b ⊆ Icc F.a F.b := Icc_subset_Icc_left ht.1
      refine ⟨F.K ∪ k '' Icc t F.b,union_subset subK ?_,Or.inl F.ea,
        Or.inr (mem_image_of_mem k (left_mem_Icc.mpr ht.2)),?_⟩
      · exact fun _ h => ⟨Or.inl (image_mono sub h),disjoint_left.mp hr h⟩
      exact hK.union _ F.eb (mem_image_of_mem k (right_mem_Icc.mpr ht.2))
        (isPreconnected_Icc.image k (hc.mono (sub.trans F.left)))
  · exact ⟨F.K,subK,F.ea,hz,hK⟩

theorem Frame.no_cut (hc : ContinuousOn k T)
    (htwo : ∀ z, {s ∈ T | k s = z}.encard ≤ 2)
    {z : S} (hz : z ∈ k '' Icc F.a F.b ∩ k '' Icc F.c F.d) :
    IsPreconnected ((k '' Icc F.a F.b ∪ F.K) \ {z}) :=
  F.no_cut_set hc htwo isPreconnected_singleton (singleton_subset_iff.mpr hz)

end Quadrisecants.Face
