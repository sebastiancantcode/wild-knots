module

public import TauCeti.Analysis.Complex.PlaneSeparation.Basic
public import TauCeti.Analysis.Normed.Module.Ball.Exterior
public import TauCeti.Topology.Frontier
public import Mathlib.Topology.Separation.DisjointCover
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

@[expose] public section

/-!
# Detouring around compact totally disconnected sets in the plane

Janiszewski's theorem and a finite partition by clopen sets give a direct
proof that a compact totally disconnected subset of the plane cannot
separate two points. To localize, keep only the clopen part near a given
path, adding the rest to the frontier of the open set.
-/

namespace WildKnot.PathAvoid
open Set Topology TopologicalSpace TauCeti Metric Bornology
noncomputable section

variable {a b : ℂ} {M E : Set ℂ}

private theorem disjoint_union {S T : Set ℂ} (hS : IsCompact S) (hT : IsCompact T)
    (hd : Disjoint S T)
    (hs : b ∈ connectedComponentIn Sᶜ a) (ht : b ∈ connectedComponentIn Tᶜ a) :
    b ∈ connectedComponentIn (S ∪ T)ᶜ a :=
  janiszewski hS.isClosed hT.isClosed hS.isBounded hT.isBounded
    (by rw [disjoint_iff_inter_eq_empty.mp hd]; exact isPreconnected_empty) hs ht

theorem plane_complement (hm : IsCompact M) (ht : IsTotallyDisconnected M)
    (ha : a ∉ M) (hb : b ∉ M) : b ∈ connectedComponentIn Mᶜ a := by
  classical
  let : CompactSpace M := isCompact_iff_compactSpace.mp hm
  let : TotallyDisconnectedSpace M := totallyDisconnectedSpace_subtype_iff.mpr ht
  have rad (x : M) : ∃ r > 0, closedBall x.val r ⊆ ({a,b} : Set ℂ)ᶜ := by
    apply nhds_basis_closedBall.mem_iff.mp
    apply ((Set.finite_singleton b).insert a).isClosed.isOpen_compl.mem_nhds
    rintro (h|h)
    · exact ha (h ▸ x.property)
    · change x.val = b at h
      exact hb (h ▸ x.property)
  choose r hr hsub using rad
  let U (x : M) := (Subtype.val : M → ℂ) ⁻¹' ball x.val (r x)
  have hU : ⋃ i, U i = univ :=
    eq_univ_of_forall fun i => mem_iUnion.mpr ⟨i,mem_ball_self (hr i)⟩
  obtain ⟨n,W,hW,hcover,hdis⟩ :=
    (IsOpenCover.of_sets (fun i => (isOpen_ball.preimage continuous_subtypeVal)) hU
      ).exists_finite_nonempty_disjoint_clopen_cover
  let K (i : Fin n) : Set ℂ := Subtype.val '' (W i : Set M)
  have hc (i : Fin n) : IsCompact (K i) :=
    (W i).isClosed.isCompact.image continuous_subtypeVal
  have hstay (i : Fin n) : b ∈ connectedComponentIn (K i)ᶜ a := by
    obtain ⟨x,hx⟩ := (hW i).2
    have hin : K i ⊆ closedBall x.val (r x) := by
      rintro _ ⟨p,hp,rfl⟩
      exact ball_subset_closedBall (hx hp)
    have ho := TauCeti.isPreconnected_compl_closedBall
      (E := ℂ) (by rw [Complex.rank_real_complex]; norm_num) x.val (r x)
    exact ho.subset_connectedComponentIn
      (fun h => hsub x h (by simp)) (compl_subset_compl.mpr hin)
      (fun h => hsub x h (by simp))
  have hfin (s : Finset (Fin n)) : b ∈ connectedComponentIn (⋃ i ∈ s, K i)ᶜ a := by
    induction s using Finset.induction_on with
    | empty => simp [connectedComponentIn_univ]
    | @insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      refine disjoint_union (hc i) (s.finite_toSet.isCompact_biUnion fun j _ => hc j)
        ?_ (hstay i) ih
      apply disjoint_left.mpr
      rintro _ ⟨p,hp,rfl⟩ h
      obtain ⟨j,hj,q,hq,e⟩ := mem_iUnion₂.mp h
      have hj' : i ≠ j := by rintro rfl; exact hi hj
      obtain rfl := Subtype.ext e
      exact disjoint_left.mp (Clopens.coe_disjoint.mpr (hdis hj')) hp hq
  apply connectedComponentIn_mono a _ (hfin Finset.univ)
  apply compl_subset_compl.mpr
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (mem_univ (⟨x,hx⟩ : M)))
  exact mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,⟨x,hx⟩,hi,rfl⟩

theorem plane_join_bounded (hm : IsCompact M) (ht : IsTotallyDisconnected M)
    (he : IsOpen E) (hbdd : IsBounded E) (ha : a ∈ E \ M) (hb : b ∈ E \ M)
    (path : JoinedIn E a b) : JoinedIn (E \ M) a b := by
  classical
  let : CompactSpace M := isCompact_iff_compactSpace.mp hm
  let : TotallyDisconnectedSpace M := totallyDisconnectedSpace_subtype_iff.mpr ht
  obtain ⟨p,hp⟩ := path
  have hr : range p ⊆ E := by rintro _ ⟨t,rfl⟩; exact hp t
  obtain ⟨C,hC,subC,Csub⟩ := exists_clopen_of_closed_subset_open
    ((isCompact_range p.continuous).isClosed.preimage (continuous_subtypeVal (p := (· ∈ M))))
    (he.preimage continuous_subtypeVal) (preimage_mono hr)
  let A := Subtype.val '' C
  let B := Subtype.val '' Cᶜ ∪ frontier E
  have ac : IsCompact A := hC.isClosed.isCompact.image continuous_subtypeVal
  have bc : IsCompact B := (hC.compl.isClosed.isCompact.image continuous_subtypeVal).union
    (hbdd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure)
  have inM : A ⊆ M := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    rintro _ ⟨p,hp,rfl⟩ (⟨q,hq,eq⟩|he')
    · obtain rfl := Subtype.ext eq
      exact hq hp
    · exact he'.2 (he.interior_eq.symm ▸ (show p.val ∈ E from Csub hp))
  have hin : range p ⊆ Bᶜ := by
    rintro x hx (⟨q,hq,rfl⟩|hf)
    · exact hq (subC hx)
    · exact hf.2 (he.interior_eq.symm ▸ hr hx)
  have ha' : a ∈ range p := ⟨0,p.source⟩
  have hb' : b ∈ range p := ⟨1,p.target⟩
  have az : a ∈ (A ∪ B)ᶜ := by
    exact fun h => h.elim (fun m => ha.2 (inM m)) (hin ha')
  have j : b ∈ connectedComponentIn (A ∪ B)ᶜ a := disjoint_union ac bc dis
    (plane_complement ac (fun t u h => ht t (u.trans inM) h)
      (fun h => ha.2 (inM h)) (fun h => hb.2 (inM h)))
    ((isPreconnected_range p.continuous).subset_connectedComponentIn ha' hin hb')
  let D := connectedComponentIn (A ∪ B)ᶜ a
  have aj : a ∈ D := mem_connectedComponentIn az
  have keep : D ⊆ (A ∪ B)ᶜ := connectedComponentIn_subset _ _
  have openD : IsOpen D := (ac.union bc).isClosed.isOpen_compl.connectedComponentIn
  have pc : IsPathConnected D := openD.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr az)
  have inner : D ⊆ E := pc.isConnected.isPreconnected.subset_of_disjoint_frontier
    (disjoint_left.mpr fun x hx hf => keep hx (Or.inr (Or.inr hf))) ⟨a,aj,ha.1⟩
  apply (pc.joinedIn _ aj _ j).mono
  intro x hx
  refine ⟨inner hx,fun hm' => keep hx ?_⟩
  by_cases h : (⟨x,hm'⟩ : M) ∈ C
  · exact Or.inl ⟨⟨x,hm'⟩,h,rfl⟩
  · exact Or.inr (Or.inl ⟨⟨x,hm'⟩,h,rfl⟩)

end
end WildKnot.PathAvoid
