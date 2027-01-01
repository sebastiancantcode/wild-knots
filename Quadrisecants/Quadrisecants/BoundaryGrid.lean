import Quadrisecants.RawDisk
import Quadrisecants.ClockCircle

/-! Finite families of disjoint closed disks, each presented with
room to move its boundary in both directions. -/
namespace Quadrisecants.BoundaryGrid
open Set Metric
noncomputable section

universe u

structure Disk (S : Type u) [TopologicalSpace S] where
  f : ℂ → S
  cont : ContinuousOn f (closedBall 0 1)
  inj : InjOn f (closedBall 0 1)
  opened : ∀ W ⊆ ball 0 1, IsOpen W → IsOpen (f '' W)
  r : ℝ
  pos : 0 < r
  lt : r < 1

variable {S : Type u} [TopologicalSpace S] {K : Set S}

namespace Disk
variable (D : Disk S)

def outer := D.f '' closedBall 0 1
def core := D.f '' closedBall 0 D.r
def inner := D.f '' ball 0 D.r

theorem inner_core : D.inner ⊆ D.core := image_mono ball_subset_closedBall
theorem core_outer : D.core ⊆ D.outer := image_mono (closedBall_subset_closedBall D.lt.le)
theorem inner_outer : D.inner ⊆ D.outer := D.inner_core.trans D.core_outer
theorem compact_outer : IsCompact D.outer :=
  (isCompact_closedBall _ _).image_of_continuousOn D.cont
theorem compact_core : IsCompact D.core :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (D.cont.mono (closedBall_subset_closedBall D.lt.le))
theorem open_inner : IsOpen D.inner := D.opened _ (ball_subset_ball D.lt.le) isOpen_ball

end Disk

structure Stage (K : Set S) where
  ι : Type u
  finite : Finite ι
  disk : ι → Disk S
  disjoint : Pairwise fun i j => Disjoint (disk i).outer (disk j).outer
  cover : K ⊆ ⋃ i, (disk i).inner
  hit : ∀ i, (K ∩ (disk i).inner).Nonempty

attribute [instance] Stage.finite

namespace Stage
variable (D E : Stage K)

def region := (⋃ i, (D.disk i).core)ᶜ

def piece := (Subtype.val : ↥Kᶜ → S) ⁻¹' D.region

def Refines : Prop := ∀ i, ∃ j, (D.disk i).outer ⊆ (E.disk j).inner

theorem open_region [T2Space S] : IsOpen D.region :=
  (isClosed_iUnion_of_finite fun i => (D.disk i).compact_core.isClosed).isOpen_compl

theorem open_piece [T2Space S] : IsOpen D.piece :=
  D.open_region.preimage continuous_subtype_val

theorem off : D.region ⊆ Kᶜ := by
  intro x hx hk
  obtain ⟨i,hi⟩ := mem_iUnion.mp (D.cover hk)
  exact hx (mem_iUnion.mpr ⟨i,(D.disk i).inner_core hi⟩)

theorem image_piece : (Subtype.val : ↥Kᶜ → S) '' D.piece = D.region :=
  image_preimage_eq_of_subset (fun x hx => ⟨⟨x,D.off hx⟩,rfl⟩)

variable {D E}

theorem Refines.region_mono (h : D.Refines E) : E.region ⊆ D.region := by
  intro x hx hxd
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxd
  obtain ⟨j,hj⟩ := h i
  exact hx (mem_iUnion.mpr ⟨j,(E.disk j).inner_core (hj ((D.disk i).core_outer hi))⟩)

theorem Refines.piece_mono (h : D.Refines E) : E.piece ⊆ D.piece :=
  preimage_mono h.region_mono

end Stage
end
end Quadrisecants.BoundaryGrid
