import Quadrisecants.FiniteCoverPairs

/-!
# Finite generation from a pairwise refinement

The smaller cover is finite and has path-connected members. Whenever
two members meet, their union is contained in a set whose loop images
are contained in finitely generated subgroups. Neither the overlaps
nor the ambient space are required to be connected.
-/

namespace Quadrisecants.FiniteCover
open Set Path.Homotopic.Quotient Trace
noncomputable section

variable {X ι κ : Type*} [TopologicalSpace X] {U : ι → Set X}
    {o x y z : X} {a : ι → X} {H : Subgroup (FundamentalGroup X o)}

private def Good (U : ι → Set X) (a : ι → X) (H : Subgroup (FundamentalGroup X o))
    {x y : X} (p : Path.Homotopic.Quotient x y) : Prop :=
  ∀ i j (hi : Joined (a i) o) (hj : Joined (a j) o)
    (l : Path (a i) x) (r : Path y (a j)), range l ⊆ U i → range r ⊆ U j →
      label hi.somePath hj.somePath ((mk l).trans (p.trans (mk r))) ∈ H

private theorem piece (pc : ∀ i, IsPathConnected (U i)) (ha : ∀ i, a i ∈ U i)
    (pairs : ∀ i j, Controls U a o i j H)
    (p : Path x y) (k : ι) (hp : range p ⊆ U k) : Good U a H (mk p) := by
  intro i j hi hj l r hl hr
  have hx := hp p.source_mem_range
  have hy := hp p.target_mem_range
  obtain ⟨s,hs⟩ := (pc k).joinedIn _ (ha k) _ hx
  have sk : range s ⊆ U k := range_subset_iff.mpr hs
  have hk : Joined (a k) o := ⟨s.trans (l.symm.trans hi.somePath)⟩
  rw [label_via _ hk.somePath _ _ _ s]
  apply H.mul_mem
  · rw [← mk_trans,← mk_trans]
    apply pairs k j ⟨y,hy,hr r.source_mem_range⟩ hk hj
    rw [Path.trans_range,Path.trans_range]
    exact union_subset (sk.trans subset_union_left) (union_subset_union hp hr)
  · rw [← mk_trans]
    apply pairs i k ⟨x,hl l.target_mem_range,hx⟩ hi hk
    rw [Path.trans_range,Path.symm_range]
    exact union_subset_union hl sk

private theorem join (cov : ∀ x, ∃ i, x ∈ U i) (pc : ∀ i, IsPathConnected (U i))
    (ha : ∀ i, a i ∈ U i)
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z)
    (hp : Good U a H p) (hq : Good U a H q) : Good U a H (p.trans q) := by
  intro i j hi hj l r hl hr
  obtain ⟨k,hk⟩ := cov y
  obtain ⟨s,hs⟩ := (pc k).joinedIn _ (ha k) _ hk
  have sk : range s ⊆ U k := range_subset_iff.mpr hs
  obtain ⟨v,_⟩ := mk_surjective q
  have ko : Joined (a k) o := ⟨s.trans (v.trans (r.trans hj.somePath))⟩
  rw [trans_assoc p,← trans_assoc (mk l),label_via _ ko.somePath _ _ _ s]
  refine H.mul_mem (hq k j ko hj s r sk hr) ?_
  rw [trans_assoc]
  exact hp i k hi ko l s.symm hl (by rw [Path.symm_range]; exact sk)

theorem fg_of_pairs [Finite ι] (o : X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (pc : ∀ i, IsPathConnected (U i))
    (small : ∀ i j, (U i ∩ U j).Nonempty → Small (U i ∪ U j)) :
    Group.FG (FundamentalGroup X o) := by
  choose a ha using fun i => (pc i).nonempty
  obtain ⟨H,hH,pairs⟩ := all_pairs o pc small ha
  obtain ⟨i,hi⟩ := cov o
  have toBase := ((pc i).joinedIn _ (ha i) _ hi).joined
  have full : H = ⊤ := by
    refine top_unique fun g _ => ?_
    obtain ⟨u,rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath toBase.somePath).surjective g
    obtain ⟨p,hp⟩ := mk_surjective (FundamentalGroup.toPath u)
    have h := subdivision op cov (Good U a H) (piece pc ha pairs) (join cov pc ha) p
      i i toBase toBase (.refl _) (.refl _)
      (by rintro _ ⟨_,rfl⟩; exact ha i) (by rintro _ ⟨_,rfl⟩; exact ha i)
    rwa [mk_refl,refl_trans,trans_refl,hp,label_loop] at h
  exact Group.fg_def.mpr (full ▸ hH)

theorem fg [Finite ι] (o : X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (pc : ∀ i, IsPathConnected (U i)) {V : κ → Set X}
    (pair : ∀ i j, (U i ∩ U j).Nonempty → ∃ k, U i ∪ U j ⊆ V k)
    (small : ∀ k, Small (V k)) : Group.FG (FundamentalGroup X o) := by
  refine fg_of_pairs o op cov pc fun i j h => ?_
  obtain ⟨k,sub⟩ := pair i j h
  exact (small k).mono sub

end
end Quadrisecants.FiniteCover
