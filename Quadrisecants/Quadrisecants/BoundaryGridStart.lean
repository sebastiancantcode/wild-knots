import Quadrisecants.BoundaryGridConnected
import Quadrisecants.BoundaryGridBarrier
import Quadrisecants.BoundaryGridChart
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! A single disk in the chart punctured at the chosen basepoint
starts the exhaustion. Its outside is a complementary domain of its
boundary path, hence is simply connected by the disk theorem. -/
namespace Quadrisecants.BoundaryGrid
open Set Metric
noncomputable section

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S] [PathConnectedSpace S]
  [LocallyPathConnectedSpace S] {K : Set S}

omit [PathConnectedSpace S] [LocallyPathConnectedSpace S] in
private theorem Disk.outside_simple (h : Face.DiskTheorem S) (D : Disk S)
    {o : S} (ho : o ∉ D.core) (pc : IsPathConnected D.coreᶜ) : IsSimplyConnected D.coreᶜ := by
  obtain ⟨x,y,p,eq,nt⟩ := D.circle
  have sub : D.coreᶜ ⊆ (range p)ᶜ := compl_subset_compl.mpr (eq.subset.trans sdiff_subset)
  have eo : o ∈ (range p)ᶜ := sub ho
  let U := connectedComponentIn (range p)ᶜ o
  have cov : U ⊆ D.coreᶜ ∪ D.inner := by
    intro z hz
    exact or_iff_not_imp_right.mpr fun ni hc =>
      connectedComponentIn_subset _ _ hz (eq.symm.subset ⟨hc,ni⟩)
  have ds : Disjoint D.coreᶜ D.inner := disjoint_left.mpr fun _ hn hi => hn (D.inner_core hi)
  have e : D.coreᶜ = U := Subset.antisymm
    (pc.isConnected.isPreconnected.subset_connectedComponentIn ho sub)
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      D.compact_core.isClosed.isOpen_compl D.open_inner ds cov ⟨o,mem_connectedComponentIn eo,ho⟩)
  obtain ⟨_,⟨q⟩⟩ := plane h (show Face.PathDomain (range p) D.coreᶜ from
    ⟨⟨x,y,p,rfl⟩,nt,o,eo,e⟩)
  let _ : SimplyConnectedSpace ℂ := SimplyConnectedSpace.ofContractible _
  exact q.symm.toHomotopyEquiv.simplyConnectedSpace

theorem start (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (h : Face.DiskTheorem S) (hk : IsCompact K) (ne : K.Nonempty) (o : ↥Kᶜ) :
    ∃ D : Stage K, o ∈ D.piece ∧ IsSimplyConnected D.piece := by
  obtain ⟨e⟩ := charts o
  have hs : K ⊆ ({o.val}ᶜ : Set S) := fun x hx he => o.property
    ((show x = o.val from he) ▸ hx)
  obtain ⟨D,inside,sub⟩ := Disk.capture e.symm isOpen_compl_singleton hk hs
  have ho : o.val ∉ D.core := fun ho => sub (D.core_outer ho) rfl
  let E : Stage K := ⟨PUnit.{u+1},inferInstance,fun _ => D,
    fun _ _ h' => (h' (Subsingleton.elim _ _)).elim,
    fun _ hx => mem_iUnion.mpr ⟨PUnit.unit,inside hx⟩, fun _ => by
      obtain ⟨x,hx⟩ := ne
      exact ⟨x,hx,inside hx⟩⟩
  have eq : E.region = D.coreᶜ := by
    change (⋃ _ : PUnit.{u+1}, D.core)ᶜ = _
    rw [iUnion_const]
  refine ⟨E,show o.val ∈ E.region from eq.symm ▸ ho,?_⟩
  apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  rw [E.image_piece,eq]
  exact D.outside_simple h ho (eq ▸ E.connected)

end
end Quadrisecants.BoundaryGrid
