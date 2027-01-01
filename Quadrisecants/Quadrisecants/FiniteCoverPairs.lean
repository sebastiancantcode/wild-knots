import Quadrisecants.FiniteCoverPaths

/-!
# Controlling paths between two chart centers

One fixed joining path and one transported finitely generated subgroup
suffice for all passages across the pair, even when the overlap has
infinitely many path components.
-/

namespace Quadrisecants.FiniteCover
open Set Path.Homotopic.Quotient Trace
noncomputable section

variable {X ι : Type*} [TopologicalSpace X] {U : ι → Set X}
    {o x y : X} {S : Set X}

/-- The image itself need not be finitely generated. -/
def Small (S : Set X) : Prop :=
  ∀ x (hx : x ∈ S), ∃ K : Subgroup (FundamentalGroup X x), K.FG ∧ loopImage hx ≤ K

theorem Small.mono {T : Set X} (h : Small T) (sub : S ⊆ T) : Small S := by
  intro x hx
  obtain ⟨K,hK,inc⟩ := h x (sub hx)
  exact ⟨K,hK,(loopImage_mono hx sub).trans inc⟩

theorem passages (h : Small S) (d : Path x o) (e : Path y o) (xy : JoinedIn S x y) :
    ∃ H : Subgroup (FundamentalGroup X o), H.FG ∧
      ∀ p : Path x y, range p ⊆ S → label d e (mk p) ∈ H := by
  obtain ⟨K,hK,inc⟩ := h x xy.source_mem
  obtain ⟨q,hq⟩ := xy
  let f := (FundamentalGroup.fundamentalGroupMulEquivOfPath d).toMonoidHom
  let l := label d e (mk q)
  let H := K.map f ⊔ Subgroup.zpowers l
  refine ⟨H,Subgroup.FG.sup (by infer_instance) (by infer_instance),?_⟩
  intro p hp
  have hq' : range q ⊆ S := range_subset_iff.mpr hq
  have loop : range (p.trans q.symm) ⊆ S := by
    rw [Path.trans_range,Path.symm_range]
    exact union_subset hp hq'
  let u := FundamentalGroup.fromPath (mk (p.trans q.symm))
  have hu : u ∈ K := inc ((loopImage_iff _ u).mpr
    ⟨p.trans q.symm,range_subset_iff.mp loop,rfl⟩)
  have h₁ : label d d (mk (p.trans q.symm)) ∈ H := by
    rw [show label d d (mk (p.trans q.symm)) = f u from label_loop d u]
    exact (show K.map f ≤ H from le_sup_left) ⟨u,hu,rfl⟩
  have h₂ : label d e (mk q) ∈ H :=
    (show Subgroup.zpowers l ≤ H from le_sup_right) (Subgroup.mem_zpowers l)
  have t := H.mul_mem h₂ h₁
  rwa [← label_trans,mk_trans,mk_symm,trans_assoc,symm_trans,trans_refl] at t

def Controls (U : ι → Set X) (a : ι → X) (o : X) (i j : ι)
    (H : Subgroup (FundamentalGroup X o)) : Prop :=
  (U i ∩ U j).Nonempty → ∀ (hi : Joined (a i) o) (hj : Joined (a j) o)
    (p : Path (a i) (a j)), range p ⊆ U i ∪ U j →
      label hi.somePath hj.somePath (mk p) ∈ H

theorem controls (o : X) (pc : ∀ i, IsPathConnected (U i))
    (small : ∀ i j, (U i ∩ U j).Nonempty → Small (U i ∪ U j))
    {a : ι → X} (ha : ∀ i, a i ∈ U i) (i j : ι) :
    ∃ H : Subgroup (FundamentalGroup X o), H.FG ∧ Controls U a o i j H := by
  by_cases hs : (U i ∩ U j).Nonempty
  · by_cases hi : Joined (a i) o
    · obtain ⟨x,hxi,hxj⟩ := hs
      have bridge : JoinedIn (U i ∪ U j) (a i) (a j) :=
        (((pc i).joinedIn _ (ha i) _ hxi).mono subset_union_left).trans
          (((pc j).joinedIn _ hxj _ (ha j)).mono subset_union_right)
      have hj := bridge.joined.symm.trans hi
      obtain ⟨H,hH,h⟩ := passages (small i j ⟨x,hxi,hxj⟩) hi.somePath hj.somePath bridge
      exact ⟨H,hH,fun _ _ _ => h⟩
    exact ⟨⊥,.bot,fun _ e => (hi e).elim⟩
  exact ⟨⊥,.bot,fun e => (hs e).elim⟩

theorem all_pairs [Finite ι] (o : X) (pc : ∀ i, IsPathConnected (U i))
    (small : ∀ i j, (U i ∩ U j).Nonempty → Small (U i ∪ U j))
    {a : ι → X} (ha : ∀ i, a i ∈ U i) :
    ∃ H : Subgroup (FundamentalGroup X o), H.FG ∧ ∀ i j, Controls U a o i j H := by
  choose G hG hp using controls o pc small ha
  refine ⟨⨆ i, ⨆ j, G i j,.iSup _ (fun i => .iSup _ (hG i)),?_⟩
  intro i j hs hi hj p h
  exact (show G i j ≤ ⨆ i, ⨆ j, G i j from
    le_iSup_of_le i (le_iSup (G i) j)) (hp i j hs hi hj p h)

end
end Quadrisecants.FiniteCover
