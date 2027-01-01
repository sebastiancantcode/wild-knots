import Quadrisecants.BoundaryGridBarrier
import Quadrisecants.BoundaryGridChart
import Quadrisecants.JordanArc
import Mathlib.Analysis.Convex.PathConnected

/-! Extract the finitely many complementary domains that meet the
compact obstacle, then shrink each of them independently. -/
namespace Quadrisecants.BoundaryGrid
open Set Metric
noncomputable section

variable {S : Type*} [TopologicalSpace S] [T2Space S] {K C : Set S}

omit [T2Space S] in
theorem stage_of_blocks (h : Face.DiskTheorem S) (hk : IsCompact K) (b : Blocks K C) :
    ∃ D : Stage K, ∀ i, Disjoint (D.disk i).outer C := by
  classical
  obtain ⟨x,y,p,off,nt,block⟩ := b
  let P := range p
  have sep : K ⊆ Pᶜ := fun _ hx hp => off hp hx
  let A := (fun x => connectedComponentIn Pᶜ x) '' K
  have hp (U : A) : Face.PathDomain P U.val := by
    obtain ⟨z,hz,e⟩ := U.property
    exact ⟨⟨x,y,p,rfl⟩,nt,z,sep hz,e.symm⟩
  have hit (U : A) : (K ∩ U.val).Nonempty := by
    obtain ⟨z,hz,e⟩ := U.property
    exact ⟨z,hz,e ▸ mem_connectedComponentIn (sep hz)⟩
  have cp (U : A) : IsCompact (K ∩ U.val) := by
    have eq : K ∩ U.val = K ∩ closure U.val := by
      refine Subset.antisymm (fun _ h => ⟨h.1,subset_closure h.2⟩) ?_
      intro z hz
      exact ⟨hz.1,((Jordan.domain_bounds (hp U)).2 hz.2).resolve_right (sep hz.1)⟩
    rw [eq]
    exact hk.inter_right isClosed_closure
  have op (U : A) := (plane h (hp U)).1
  have cov : K ⊆ ⋃ U : A, U.val := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨_,z,hz,rfl⟩,mem_connectedComponentIn (sep hz)⟩
  obtain ⟨F,hs⟩ := hk.elim_finite_subcover (fun U : A => U.val) op cov
  choose D inside sub using fun i : ↥F =>
    Disk.capture (plane h (hp i.val)).2.some (op i.val) (cp i.val) inter_subset_right
  have ds : Pairwise fun i j : ↥F => Disjoint (D i).outer (D j).outer := by
    intro i j hne
    apply Disjoint.mono (sub i) (sub j)
    rw [disjoint_left]
    intro z hi hj
    obtain ⟨a,_,ea⟩ := i.val.property
    obtain ⟨b,_,eb⟩ := j.val.property
    rw [← ea] at hi
    rw [← eb] at hj
    exact hne (Subtype.ext (Subtype.ext
      (ea.symm.trans ((connectedComponentIn_eq hi).trans ((connectedComponentIn_eq hj).symm.trans eb)))))
  have cv : K ⊆ ⋃ i : ↥F, (D i).inner := by
    intro z hz
    obtain ⟨U,hU,hzU⟩ := mem_iUnion₂.mp (hs hz)
    exact mem_iUnion.mpr ⟨⟨U,hU⟩,inside ⟨U,hU⟩ ⟨hz,hzU⟩⟩
  have ht (i : ↥F) : (K ∩ (D i).inner).Nonempty := by
    obtain ⟨z,hk,hz⟩ := hit i.val
    exact ⟨z,hk,inside i ⟨hk,hz⟩⟩
  refine ⟨⟨↥F,inferInstance,D,ds,cv,ht⟩,?_⟩
  intro i
  apply Disjoint.mono_left (sub i)
  obtain ⟨z,hz,e⟩ := i.val.property
  rw [← e]
  exact block _ isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    ⟨z,mem_connectedComponentIn (sep hz),hz⟩

namespace Stage

omit [T2Space S] in
theorem refines_of_subset {D E : Stage K}
    (h : ∀ i, (D.disk i).outer ⊆ ⋃ j, (E.disk j).inner) : D.Refines E := by
  intro i
  obtain ⟨x,hx,hxi⟩ := D.hit i
  obtain ⟨j,hxj⟩ := mem_iUnion.mp (E.cover hx)
  let V := ⋃ k, ⋃ (_ : k ≠ j), (E.disk k).inner
  have ov : IsOpen V := isOpen_iUnion fun k => isOpen_iUnion fun _ => (E.disk k).open_inner
  have ds : Disjoint (E.disk j).inner V := by
    rw [disjoint_left]
    intro y hy hv
    obtain ⟨k,hn,hk⟩ := mem_iUnion₂.mp hv
    exact disjoint_left.mp (E.disjoint hn) ((E.disk k).inner_outer hk) ((E.disk j).inner_outer hy)
  have cv : (D.disk i).outer ⊆ (E.disk j).inner ∪ V := by
    intro y hy
    obtain ⟨k,hk⟩ := mem_iUnion.mp (h i hy)
    by_cases e : k = j
    · exact Or.inl (e ▸ hk)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k,e,hk⟩)
  have pc : IsPreconnected (D.disk i).outer :=
    (convex_closedBall (0:ℂ) 1).isPreconnected.image _ (D.disk i).cont
  exact ⟨j,pc.subset_left_of_subset_union (E.disk j).open_inner ov ds cv
    ⟨x,(D.disk i).inner_outer hxi,hxj⟩⟩

theorem refine_away [CompactSpace S] (D : Stage K)
    (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (h : Face.DiskTheorem S) (hk : IsCompact K)
    (ne : K.Nonempty) (pc : IsPathConnected Kᶜ) (hc : IsCompact C) (off : C ⊆ Kᶜ) :
    ∃ E : Stage K, E.Refines D ∧ C ⊆ E.region := by
  let F := (⋃ i, (D.disk i).inner)ᶜ
  have cp : IsCompact F := (isOpen_iUnion fun i => (D.disk i).open_inner).isClosed_compl.isCompact
  have free : F ⊆ Kᶜ := compl_subset_compl.mpr D.cover
  obtain ⟨E,he⟩ := stage_of_blocks h hk (barrier charts hk.isClosed ne pc
    (hc.union cp) (union_subset off free))
  refine ⟨E,refines_of_subset ?_,?_⟩
  · intro i x hx
    exact of_not_not fun hn => disjoint_left.mp (he i) hx (Or.inr hn)
  · intro x hx hx'
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx'
    exact disjoint_left.mp (he i) ((E.disk i).core_outer hi) (Or.inl hx)

end Stage
end
end Quadrisecants.BoundaryGrid
