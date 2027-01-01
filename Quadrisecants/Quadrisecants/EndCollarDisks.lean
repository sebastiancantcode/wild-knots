import Quadrisecants.EndCollarBoundary

/-!
# Cutting disks out of the boundary

Open plane charts cover the surviving boundary. One common finite
radius suffices to capture every point of the compact obstruction.
Compact closed disks in the charts ensure that even the closure of
the removed region misses the deleted set.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology unitInterval
noncomputable section

universe u
variable {S N : Type u} [TopologicalSpace S] [TopologicalSpace N]
    {F ι : Type*} [MetricSpace F] [Zero F] {d : ι → F → S}

def disks (d : ι → F → S) (r : ℝ) := ⋃ i, d i '' ball 0 r

theorem open_disks (op : ∀ i, IsOpenEmbedding (d i)) (r : ℝ) : IsOpen (disks d r) :=
  isOpen_iUnion fun i => (op i).isOpenMap _ isOpen_ball

theorem captures {A : Set S} (ca : IsCompact A) (op : ∀ i, IsOpenEmbedding (d i))
    (cov : A ⊆ ⋃ i, range (d i)) :
    ∃ r : ℝ, 0 < r ∧ A ⊆ disks d r := by
  have mono : Monotone (disks d) := fun _ _ h => iUnion_mono fun _ =>
    image_mono (ball_subset_ball h)
  have all : A ⊆ ⋃ r, disks d r := by
    intro a ha
    obtain ⟨i,x,rfl⟩ := mem_iUnion.mp (cov ha)
    exact mem_iUnion.mpr ⟨dist x 0 + 1,mem_iUnion.mpr ⟨i,x,
      mem_ball.mpr (lt_add_of_pos_right _ zero_lt_one),rfl⟩⟩
  obtain ⟨r,hr⟩ := ca.elim_directed_cover (disks d) (open_disks op) all
    (fun a b => ⟨max a b,mono (le_max_left _ _),mono (le_max_right _ _)⟩)
  exact ⟨max r 1,zero_lt_one.trans_le (le_max_right _ _),hr.trans (mono (le_max_left _ _))⟩

variable [Finite ι] [ProperSpace F] [T2Space S]

theorem closure_disks (op : ∀ i, IsOpenEmbedding (d i)) (r : ℝ) :
    closure (disks d r) ⊆ ⋃ i, range (d i) := by
  let C := ⋃ i, d i '' closedBall 0 r
  have closed : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_closedBall _ _).image (op i).continuous).isClosed
  have sub : disks d r ⊆ C := iUnion_mono fun _ => image_mono ball_subset_closedBall
  exact (closure_minimal sub closed).trans (iUnion_mono fun _ => image_subset_range _ _)

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace S] [CompactSpace N] [T2Space N]
    {K L J O U : Set Y} {p : Y} {Λ : Set N} {c : C(S × I,N)}

/-- It suffices to know that loops in the remainder are detected by
abelianization. A retraction will give this for one or two planes. -/
theorem Retained.of_planes (R : Retained K L J O p U) (e : ↥Λᶜ ≃ₜ ↥(L \ J))
    (inj : Function.Injective c) (near : Λ ⊆ interior (range c))
    (free : ∀ q : S × I, 0 < q.2 → c q ∉ Λ)
    (op : ∀ i, IsOpenEmbedding (d i))
    (cov : ∀ z, c (z,0) ∉ Λ ↔ z ∈ ⋃ i, range (d i))
    (shape : ∀ r : ℝ, 0 < r → AbelianLoops ↥(disks d r)ᶜ) :
    HasEnd.{u} K p (U \ K) := by
  let D := Subtype.val '' {y : ↥Λᶜ | (e y).val ∉ O}
  let A := (fun z => c (z,0)) ⁻¹' D
  have cd : IsCompact D := (R.compact_preimage e).image continuous_subtype_val
  have ca : IsCompact A :=
    (cd.isClosed.preimage (c.continuous.comp (continuous_id.prodMk continuous_const))).isCompact
  have all : A ⊆ ⋃ i, range (d i) := by
    rintro z ⟨y,_,hy⟩
    apply (cov z).mp
    change y.val = c (z,0) at hy
    rw [← hy]
    exact y.property
  obtain ⟨r,hr,inc⟩ := captures ca op all
  exact R.hasEnd e inj near free (open_disks op r)
    (fun z hz => (cov z).mpr (closure_disks op r hz))
    (fun _ y eq h => inc ⟨y,h,eq.symm⟩) (shape r hr)

end
end Quadrisecants.EndCollar
