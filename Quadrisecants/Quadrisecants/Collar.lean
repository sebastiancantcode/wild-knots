import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
# A radial subdisk for the Jordan separator (§2.2)

In a real normed space the radial graph is the image of the unit sphere
under an explicit ambient homeomorphism. The contact and injectivity
arguments use the compact inverse image of the trimmed path as input.
-/

namespace Quadrisecants.Collar

open Set Metric NormedSpace
open scoped Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E}

/-- On the unit sphere this is the prescribed radius. -/
def radius (P : Set E) (u : E) : ℝ := 1 - infDist u P / 4

def disk (P : Set E) : Set E := {x | ‖x‖ ≤ radius P (normalize x)}

omit [NormedSpace ℝ E] in
theorem continuous_radius (P : Set E) : Continuous (radius P) :=
  continuous_const.sub ((continuous_infDist_pt P).div_const _)

omit [NormedSpace ℝ E] in
theorem radius_le_one (P : Set E) (u : E) : radius P u ≤ 1 :=
  sub_le_self _ (div_nonneg infDist_nonneg (by norm_num))

variable (hne : P.Nonempty) (hsub : P ⊆ closedBall (0 : E) 1)

include hne hsub in
theorem half_le_radius (x : E) : 1 / 2 ≤ radius P (normalize x) := by
  obtain ⟨p, hp⟩ := hne
  have hu : ‖normalize x‖ ≤ 1 := mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall x)
  have hdist : infDist (normalize x) P ≤ ‖normalize x‖ + ‖p‖ := by
    refine (infDist_le_dist_of_mem hp).trans ?_
    rw [dist_eq_norm]
    exact norm_sub_le _ _
  unfold radius
  linarith [mem_closedBall_zero_iff.mp (hsub hp)]

include hne hsub in
theorem radius_pos (x : E) : 0 < radius P (normalize x) :=
  lt_of_lt_of_le (by norm_num) (half_le_radius hne hsub x)

/-- Bounded radial scaling is continuous at the origin even though
the direction has no limit there. -/
private theorem continuous_scale (r : E → ℝ)
    (hc : ∀ x : E, x ≠ 0 → ContinuousAt (fun y => r (normalize y)) x)
    (hb : ∀ x : E, ‖r (normalize x)‖ ≤ 2) :
    Continuous (fun x => r (normalize x) • x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, smul_zero]
    refine squeeze_zero_norm (a := fun y : E => 2 * ‖y‖) (fun y => ?_) ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hb y) (norm_nonneg _)
    · have hh : Continuous (fun y : E => (2 : ℝ) * ‖y‖) :=
        continuous_const.mul continuous_norm
      simpa only [norm_zero, mul_zero] using hh.tendsto 0
  exact (hc x hx).smul continuousAt_id

private theorem continuousAt_radius_dir (P : Set E) (x : E) (hx : x ≠ 0) :
    ContinuousAt (fun y => radius P (normalize y)) x := by
  have hu : ContinuousAt NormedSpace.normalize x :=
    (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id
  exact (continuous_radius P).continuousAt.comp hu

/-- Scale each ray by its positive radius, with the inverse scaling
by the reciprocal on the same ray. -/
def shrink (hn : P.Nonempty) (hs : P ⊆ closedBall (0 : E) 1) : E ≃ₜ E where
  toFun x := radius P (normalize x) • x
  invFun x := (radius P (normalize x))⁻¹ • x
  left_inv x := by
    dsimp only
    have h := radius_pos hn hs x
    rw [normalize_smul_of_pos h, inv_smul_smul₀ h.ne']
  right_inv x := by
    dsimp only
    have h := radius_pos hn hs x
    rw [normalize_smul_of_pos (inv_pos.mpr h), smul_inv_smul₀ h.ne']
  continuous_toFun := continuous_scale (radius P) (continuousAt_radius_dir P) (by
    intro x
    rw [Real.norm_of_nonneg (radius_pos hn hs x).le]
    exact (radius_le_one _ _).trans (by norm_num))
  continuous_invFun := continuous_scale (fun u => (radius P u)⁻¹)
    (fun x hx => (continuousAt_radius_dir P x hx).inv₀ (radius_pos hn hs x).ne') (by
      intro x
      have h := radius_pos hn hs x
      rw [Real.norm_of_nonneg (inv_pos.mpr h).le, inv_le_iff_one_le_mul₀ h]
      linarith [half_le_radius hn hs x])

theorem shrink_closedBall : shrink hne hsub '' closedBall (0 : E) 1 = disk P := by
  rw [Homeomorph.image_eq_preimage_symm]
  ext x
  rw [mem_preimage, mem_closedBall_zero_iff]
  change ‖(radius P (normalize x))⁻¹ • x‖ ≤ 1 ↔ ‖x‖ ≤ radius P (normalize x)
  have h := radius_pos hne hsub x
  rw [norm_smul_of_nonneg (inv_pos.mpr h).le, inv_mul_le_one₀ h]

include hne hsub in
theorem interior_disk : interior (disk P) = {x | ‖x‖ < radius P (normalize x)} := by
  rw [← shrink_closedBall hne hsub, ← Homeomorph.image_interior, interior_closedBall _ one_ne_zero,
    Homeomorph.image_eq_preimage_symm]
  ext x
  rw [mem_preimage, mem_ball_zero_iff]
  change ‖(radius P (normalize x))⁻¹ • x‖ < 1 ↔ ‖x‖ < radius P (normalize x)
  have h := radius_pos hne hsub x
  rw [norm_smul_of_nonneg (inv_pos.mpr h).le, inv_mul_lt_one₀ h]

include hne hsub in
theorem frontier_disk :
    frontier (disk P) = (fun u => radius P u • u) '' sphere (0 : E) 1 := by
  rw [← shrink_closedBall hne hsub, ← Homeomorph.image_frontier, frontier_closedBall _ one_ne_zero]
  apply Set.image_congr
  intro u hu
  change radius P (normalize u) • u = radius P u • u
  rw [normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hu)]

include hne hsub in
theorem isClosed_disk : IsClosed (disk P) := by
  rw [← shrink_closedBall hne hsub]
  exact (shrink hne hsub).isClosedMap _ isClosed_closedBall

theorem disk_subset (P : Set E) : disk P ⊆ closedBall (0 : E) 1 :=
  fun _ hx => mem_closedBall_zero_iff.mpr (le_trans hx (radius_le_one _ _))

theorem interior_subset_ball (P : Set E) : interior (disk P) ⊆ ball (0 : E) 1 := by
  rw [← interior_closedBall _ one_ne_zero]
  exact interior_mono (disk_subset P)

include hsub in
/-- The distance estimate also holds at the origin with the convention
`normalize 0 = 0`. -/
theorem direction_distance {x : E} (hx : x ∈ P) :
    infDist (normalize x) P ≤ 1 - ‖x‖ := by
  have hn := sub_nonneg.mpr (mem_closedBall_zero_iff.mp (hsub hx))
  have hu : ‖normalize x‖ ≤ 1 := mem_closedBall_zero_iff.mp (inv_norm_smul_mem_unitClosedBall x)
  calc
    infDist (normalize x) P ≤ dist (normalize x) x := infDist_le_dist_of_mem hx
    _ = ‖(1 - ‖x‖) • normalize x‖ := by rw [dist_eq_norm, sub_smul, one_smul, norm_smul_normalize]
    _ ≤ 1 - ‖x‖ := by rw [norm_smul_of_nonneg hn]; exact mul_le_of_le_one_right hn hu

include hsub in
theorem subset_disk : P ⊆ disk P := by
  intro x hx
  change ‖x‖ ≤ 1 - infDist (normalize x) P / 4
  linarith [direction_distance hsub hx, mem_closedBall_zero_iff.mp (hsub hx)]

include hne hsub in
theorem strictly_inside : P ∩ ball (0 : E) 1 ⊆ interior (disk P) := by
  rw [interior_disk hne hsub]
  rintro x ⟨hx, hb⟩
  change ‖x‖ < 1 - infDist (normalize x) P / 4
  linarith [direction_distance hsub hx, mem_ball_zero_iff.mp hb]

include hne hsub in
theorem disk_inter_sphere (hc : IsCompact P) :
    disk P ∩ sphere (0 : E) 1 = P ∩ sphere (0 : E) 1 := by
  refine Subset.antisymm ?_ (fun _ h => ⟨subset_disk hsub h.1, h.2⟩)
  rintro x ⟨hx, hu⟩
  have h := mem_sphere_zero_iff_norm.mp hu
  refine ⟨(hc.isClosed.mem_iff_infDist_zero hne).mpr ?_, hu⟩
  change ‖x‖ ≤ 1 - infDist (normalize x) P / 4 at hx
  rw [normalize_eq_self_of_norm_eq_one h, h] at hx
  linarith [show 0 ≤ infDist x P from infDist_nonneg]

include hne hsub in
theorem frontier_inter_sphere (hc : IsCompact P) :
    frontier (disk P) ∩ sphere (0 : E) 1 = P ∩ sphere (0 : E) 1 := by
  rw [← disk_inter_sphere hne hsub hc, (isClosed_disk hne hsub).frontier_eq]
  refine Subset.antisymm (fun _ h => ⟨h.1.1, h.2⟩) ?_
  rintro x ⟨hx, hu⟩
  exact ⟨⟨hx, fun hi => (mem_ball_zero_iff.mp (interior_subset_ball P hi)).ne
    (mem_sphere_zero_iff_norm.mp hu)⟩, hu⟩

include hne hsub in
theorem frontier_inter_P :
    frontier (disk P) ∩ P = P ∩ sphere (0 : E) 1 := by
  rw [(isClosed_disk hne hsub).frontier_eq]
  apply Subset.antisymm
  · rintro x ⟨⟨_, hi⟩, hx⟩
    refine ⟨hx, mem_sphere_zero_iff_norm.mpr ?_⟩
    exact (mem_closedBall_zero_iff.mp (hsub hx)).eq_or_lt.resolve_right
      (fun h => hi (strictly_inside hne hsub ⟨hx, mem_ball_zero_iff.mpr h⟩))
  · rintro x ⟨hx, hu⟩
    exact ⟨⟨subset_disk hsub hx, fun hi => (mem_ball_zero_iff.mp (interior_subset_ball P hi)).ne
      (mem_sphere_zero_iff_norm.mp hu)⟩, hx⟩

variable {Y : Type*} {φ : E → Y}

include hne hsub in
theorem disk_subset_union (hc : IsCompact P) :
    disk P ⊆ ball (0 : E) 1 ∪ (P ∩ sphere (0 : E) 1) := by
  intro x hx
  rcases (mem_closedBall_zero_iff.mp (disk_subset P hx)).lt_or_eq with h | h
  · exact Or.inl (mem_ball_zero_iff.mpr h)
  · right
    rw [← disk_inter_sphere hne hsub hc]
    exact ⟨hx, mem_sphere_zero_iff_norm.mpr h⟩

include hne hsub in
/-- Singleton fibers over the contact values imply the weaker hypothesis
`hf` that the boundary restriction is injective on the contacts. -/
theorem injOn_disk (hc : IsCompact P) (hi : InjOn φ (ball (0 : E) 1))
    (hd : Disjoint (φ '' ball (0 : E) 1) (φ '' sphere (0 : E) 1))
    (hf : InjOn φ (P ∩ sphere (0 : E) 1)) : InjOn φ (disk P) := by
  have hs : Disjoint (ball (0 : E) 1) (P ∩ sphere (0 : E) 1) :=
    Set.disjoint_left.mpr fun _ hb hu =>
      (mem_ball_zero_iff.mp hb).ne (mem_sphere_zero_iff_norm.mp hu.2)
  refine InjOn.mono (disk_subset_union hne hsub hc) ((injOn_union hs).mpr ⟨hi, hf, ?_⟩)
  intro x hx y hy h
  exact Set.disjoint_left.mp hd ⟨x, hx, h⟩ ⟨y, hy.2, rfl⟩

include hne hsub in
/-- If the sphere maps into `K` and the open ball misses it, precisely
the contact values survive in the intersection. -/
theorem image_disk_inter (hc : IsCompact P) {K : Set Y}
    (hi : Disjoint (φ '' ball (0 : E) 1) K) (hb : MapsTo φ (sphere (0 : E) 1) K) :
    (φ '' disk P) ∩ K = φ '' (P ∩ sphere (0 : E) 1) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x, hx, rfl⟩, hk⟩
    refine ⟨x, ?_, rfl⟩
    exact (disk_subset_union hne hsub hc hx).resolve_left
      (fun h => Set.disjoint_left.mp hi ⟨x, h, rfl⟩ hk)
  · rintro _ ⟨x, ⟨hx, hu⟩, rfl⟩
    exact ⟨⟨x, subset_disk hsub hx, rfl⟩, hb hu⟩

variable [TopologicalSpace Y]

include hne hsub in
/-- Openness on the open ball transfers strict containment to the target. -/
theorem image_strictly_inside
    (ho : ∀ V ⊆ ball (0 : E) 1, IsOpen V → IsOpen (φ '' V)) :
    (φ '' P) \ (φ '' (P ∩ sphere (0 : E) 1)) ⊆ interior (φ '' disk P) := by
  rintro _ ⟨⟨x, hx, rfl⟩, hn⟩
  have hb : x ∈ ball (0 : E) 1 := by
    apply mem_ball_zero_iff.mpr
    exact (mem_closedBall_zero_iff.mp (hsub hx)).lt_or_eq.resolve_right
      (fun h => hn ⟨x, ⟨hx, mem_sphere_zero_iff_norm.mpr h⟩, rfl⟩)
  have hop := ho _ (interior_subset_ball P) isOpen_interior
  exact interior_maximal (image_mono interior_subset) hop
    ⟨x, strictly_inside hne hsub ⟨hx, hb⟩, rfl⟩

variable [FiniteDimensional ℝ E] [T2Space Y]

include hne hsub in
theorem closedEmbedding_disk (hc : IsCompact P)
    (hφ : ContinuousOn φ (closedBall (0 : E) 1)) (hi : InjOn φ (ball (0 : E) 1))
    (hd : Disjoint (φ '' ball (0 : E) 1) (φ '' sphere (0 : E) 1))
    (hf : InjOn φ (P ∩ sphere (0 : E) 1)) :
    Topology.IsClosedEmbedding ((disk P).domRestrict φ) := by
  have hcompact := (isCompact_closedBall (0 : E) 1).of_isClosed_subset
    (isClosed_disk hne hsub) (disk_subset P)
  let _ : CompactSpace (disk P) := isCompact_iff_compactSpace.mp hcompact
  apply (hφ.mono (disk_subset P)).domRestrict.isClosedEmbedding
  exact fun x y h => Subtype.ext (injOn_disk hne hsub hc hi hd hf x.2 y.2 h)

/-- The resulting image is a closed disk, with explicit parametrization
`φ ∘ shrink`. -/
theorem image_homeomorph (hc : IsCompact P)
    (hφ : ContinuousOn φ (closedBall (0 : E) 1)) (hi : InjOn φ (ball (0 : E) 1))
    (hd : Disjoint (φ '' ball (0 : E) 1) (φ '' sphere (0 : E) 1))
    (hf : InjOn φ (P ∩ sphere (0 : E) 1)) :
    ∃ e : closedBall (0 : E) 1 ≃ₜ (φ '' disk P), ∀ x, (e x).val = φ (shrink hne hsub x) := by
  let a : closedBall (0 : E) 1 ≃ₜ disk P :=
    (shrink hne hsub).sets (by rw [← shrink_closedBall hne hsub, Homeomorph.preimage_image])
  let b := (closedEmbedding_disk hne hsub hc hφ hi hd hf).toIsEmbedding.toHomeomorph
  exact ⟨(a.trans b).trans (Homeomorph.setCongr (range_domRestrict φ (disk P))), fun _ => rfl⟩

include hne hsub in
/-- In the separator application, `φ '' P` is the trimmed path. Its
contacts with `K` have unique preimages in the original closed ball.
The open-ball parametrization is assumed open onto an open domain. -/
theorem separator_disk (hc : IsCompact P) {K : Set Y}
    (hφ : ContinuousOn φ (closedBall (0 : E) 1)) (hi : InjOn φ (ball (0 : E) 1))
    (ho : ∀ V ⊆ ball (0 : E) 1, IsOpen V → IsOpen (φ '' V))
    (hd : Disjoint (φ '' ball (0 : E) 1) K) (hb : MapsTo φ (sphere (0 : E) 1) K)
    (hf : ∀ y ∈ (φ '' P) ∩ K, (closedBall (0 : E) 1 ∩ φ ⁻¹' {y}).Subsingleton) :
    ∃ D : Set Y, Nonempty (closedBall (0 : E) 1 ≃ₜ D) ∧
      φ '' P ⊆ D ∧ D ∩ K = (φ '' P) ∩ K ∧ (φ '' P) \ K ⊆ interior D := by
  have hi' : InjOn φ (P ∩ sphere (0 : E) 1) := by
    rintro x ⟨hx, hu⟩ z ⟨hz, _⟩ he
    exact hf (φ x) ⟨⟨x, hx, rfl⟩, hb hu⟩ ⟨hsub hx, rfl⟩ ⟨hsub hz, he.symm⟩
  obtain ⟨e, _⟩ := image_homeomorph hne hsub hc hφ hi (hd.mono_right hb.image_subset) hi'
  have hm : φ '' P ⊆ φ '' disk P := image_mono (subset_disk hsub)
  refine ⟨φ '' disk P, ⟨e⟩, hm, ?_, ?_⟩
  · refine Subset.antisymm ?_ (fun _ h => ⟨hm h.1, h.2⟩)
    rw [image_disk_inter hne hsub hc hd hb]
    rintro _ ⟨x, ⟨hx, hu⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, hb hu⟩
  · rintro y ⟨hy, hk⟩
    refine image_strictly_inside hne hsub ho ⟨hy, ?_⟩
    rintro ⟨x, ⟨_, hu⟩, rfl⟩
    exact hk (hb hu)

end
end Quadrisecants.Collar
