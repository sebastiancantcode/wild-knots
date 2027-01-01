import Quadrisecants.BoundaryGrid
import Quadrisecants.BoxBoundary

/-! Removing the cores of finitely many disjoint collared disks preserves
path connectedness. Each removal uses the connected open annulus. -/
namespace Quadrisecants.BoundaryGrid
open Set Metric Reclock
noncomputable section

variable {S : Type*} [TopologicalSpace S] {K : Set S}

theorem Disk.annulus (D : Disk S) : IsPathConnected ((D.f '' ball 0 1) ∩ D.coreᶜ) := by
  let _ : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0,left_mem_Icc.mpr zero_le_one⟩)
  have pc : IsPathConnected (sphere (0 : ℂ) 1) :=
    range_θ ▸ isPathConnected_range continuous_θ
  let T := Ioo D.r 1 ×ˢ sphere (0 : ℂ) 1
  let f : ℝ × ℂ → ℂ := fun a => a.1 • a.2
  have ht : IsPathConnected T :=
    ((convex_Ioo _ _).isPathConnected (nonempty_Ioo.mpr D.lt)).prod pc
  have hn (a : ℝ × ℂ) (ha : a ∈ T) : ‖f a‖ = a.1 := by
    change ‖a.1 • a.2‖ = a.1
    rw [norm_smul_of_nonneg (D.pos.trans ha.1.1).le,mem_sphere_zero_iff_norm.mp ha.2,mul_one]
  have hs : f '' T ⊆ ball 0 1 := by
    rintro _ ⟨a,ha,rfl⟩
    exact mem_ball_zero_iff.mpr ((hn a ha).trans_lt ha.1.2)
  have eq : (D.f '' ball 0 1) ∩ D.coreᶜ = D.f '' (f '' T) := by
    ext x
    constructor
    · rintro ⟨⟨z,hz,rfl⟩,h⟩
      have lo : D.r < ‖z‖ := lt_of_not_ge (fun le => h ⟨z,mem_closedBall_zero_iff.mpr le,rfl⟩)
      have pos := D.pos.trans lo
      have hn' : ‖z‖⁻¹ • z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_of_nonneg pos.le,
          inv_mul_cancel₀ pos.ne']
      exact ⟨z,⟨(‖z‖, ‖z‖⁻¹ • z),⟨⟨lo,mem_ball_zero_iff.mp hz⟩,hn'⟩,smul_inv_smul₀ pos.ne' z⟩,rfl⟩
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
      have hb := hs (mem_image_of_mem f ha)
      refine ⟨⟨_,hb,rfl⟩,?_⟩
      rintro ⟨z,hz,h⟩
      have he := D.inj (closedBall_subset_closedBall D.lt.le hz) (ball_subset_closedBall hb) h
      exact ha.1.1.not_ge ((hn a ha) ▸ (mem_closedBall_zero_iff.mp (he ▸ hz)))
  rw [eq]
  exact (ht.image (show Continuous f by unfold f; fun_prop)).image'
    (D.cont.mono (hs.trans ball_subset_closedBall))

namespace Stage
variable [T2Space S] [LocallyPathConnectedSpace S] [PathConnectedSpace S] (D : Stage K)

theorem connected : IsPathConnected D.region := by
  classical
  let A (F : Finset D.ι) := (⋃ i ∈ F, (D.disk i).core)ᶜ
  have all (F : Finset D.ι) : IsPathConnected (A F) := by
    induction F using Finset.induction_on with
    | empty => simpa [A] using (isPathConnected_univ (X := S))
    | @insert i F hi ih =>
      have hA : IsOpen (A F) :=
        (F.finite_toSet.isClosed_biUnion (fun j _ => (D.disk j).compact_core.isClosed)).isOpen_compl
      have sub : (D.disk i).f '' ball 0 1 ⊆ A F := by
        intro x hx hn
        obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hn
        exact disjoint_left.mp (D.disjoint (show i ≠ j from fun e => hi (e.symm ▸ hj)))
          (image_mono ball_subset_closedBall hx) ((D.disk j).core_outer hxj)
      have cov : A F ⊆ (D.disk i).f '' ball 0 1 ∪ (D.disk i).coreᶜ := by
        intro x _
        exact or_iff_not_imp_left.mpr fun h hx =>
          h (image_mono (closedBall_subset_ball (D.disk i).lt) hx)
      have h := Family.BoxBoundary.outside_connected
        ((D.disk i).opened _ Subset.rfl isOpen_ball)
        (D.disk i).compact_core.isClosed.isOpen_compl hA sub cov ih (D.disk i).annulus
      simpa [A,compl_union,inter_comm] using h
  let _ := Fintype.ofFinite D.ι
  simpa [A,region] using all Finset.univ

theorem piece_connected : IsPathConnected D.piece := by
  apply Topology.IsEmbedding.subtypeVal.toIsInducing.isPathConnected_iff.mpr
  rw [D.image_piece]
  exact D.connected

end Stage
end
end Quadrisecants.BoundaryGrid
