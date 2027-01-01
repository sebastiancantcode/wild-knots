import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Extending sphere maps over the center

For the last paragraph of §1, angular motion may depend continuously on
the positive radius without having any limit as the radius tends to zero.
Norm preservation controls continuity at the center. Compactness of the
closed ball supplies continuity of the inverse without a formula for it.
-/

namespace Quadrisecants.Polar

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : ℝ} {F : ℝ → E → E}

/-- Use the same expression at the center, where the outer scalar is zero. -/
noncomputable def radial (F : ℝ → E → E) (x : E) : E :=
  ‖x‖ • F ‖x‖ (‖x‖⁻¹ • x)

@[simp] theorem radial_zero (F : ℝ → E → E) : radial F 0 = 0 := by
  simp [radial]

theorem direction_mem {x : E} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem norm_radial
    (hb : ∀ t ∈ Ioc 0 r, BijOn (F t) (sphere (0 : E) 1) (sphere (0 : E) 1))
    {x : E} (hx : x ∈ closedBall (0 : E) r) : ‖radial F x‖ = ‖x‖ := by
  by_cases h : x = 0
  · simp [h]
  have ht : ‖x‖ ∈ Ioc 0 r :=
    ⟨norm_pos_iff.mpr h, mem_closedBall_zero_iff.mp hx⟩
  have hu := (hb ‖x‖ ht).mapsTo (direction_mem h)
  rw [radial, norm_smul_of_nonneg (norm_nonneg _), mem_sphere_zero_iff_norm.mp hu, mul_one]

/-- Joint continuity is only used away from the center. -/
theorem continuousOn_radial
    (hc : ContinuousOn (Function.uncurry F) (Ioc 0 r ×ˢ sphere (0 : E) 1))
    (hb : ∀ t ∈ Ioc 0 r, BijOn (F t) (sphere (0 : E) 1) (sphere (0 : E) 1)) :
    ContinuousOn (radial F) (closedBall (0 : E) r) := by
  intro x hx
  by_cases h : x = 0
  · subst x
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy hd
    rwa [radial_zero, dist_zero_right, norm_radial hb hy, ← dist_zero_right]
  let q : E → ℝ × E := fun y => (‖y‖, ‖y‖⁻¹ • y)
  have hq : ContinuousAt q x :=
    continuous_norm.continuousAt.prodMk
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr h)).smul continuousAt_id)
  let S := closedBall (0 : E) r ∩ ({0} : Set E)ᶜ
  have hS : S ∈ 𝓝[closedBall (0 : E) r] x :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (isClosed_singleton.isOpen_compl.mem_nhds h))
  have hm : MapsTo q S (Ioc 0 r ×ˢ sphere (0 : E) 1) := by
    intro y hy
    exact ⟨⟨norm_pos_iff.mpr hy.2, mem_closedBall_zero_iff.mp hy.1⟩, direction_mem hy.2⟩
  have hv := (hc _ (hm (show x ∈ S from ⟨hx, h⟩))).comp hq.continuousWithinAt hm
  exact (continuous_norm.continuousAt.continuousWithinAt.smul hv).mono_of_mem_nhdsWithin hS

/-- The radius recovers the fiber, and each sphere map gives the
unique angular preimage in that fiber. -/
theorem bijOn_radial
    (hb : ∀ t ∈ Ioc 0 r, BijOn (F t) (sphere (0 : E) 1) (sphere (0 : E) 1)) :
    BijOn (radial F) (closedBall (0 : E) r) (closedBall (0 : E) r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [mem_closedBall_zero_iff, norm_radial hb hx]
    exact mem_closedBall_zero_iff.mp hx
  · intro x hx y hy he
    have hnorm : ‖x‖ = ‖y‖ := by rw [← norm_radial hb hx, he, norm_radial hb hy]
    by_cases hx0 : x = 0
    · subst x
      rw [norm_zero] at hnorm
      exact (norm_eq_zero.mp hnorm.symm).symm
    have hne := norm_ne_zero_iff.mpr hx0
    have hy0 : y ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ hne)
    have ht : ‖x‖ ∈ Ioc 0 r :=
      ⟨norm_pos_iff.mpr hx0, mem_closedBall_zero_iff.mp hx⟩
    have hdir : ‖x‖⁻¹ • x = ‖y‖⁻¹ • y := by
      apply (hb _ ht).injOn (direction_mem hx0) (direction_mem hy0)
      unfold radial at he
      rw [← hnorm] at he ⊢
      exact (smul_right_inj hne).mp he
    rw [← hnorm] at hdir
    exact (smul_right_inj (inv_ne_zero hne)).mp hdir
  · intro y hy
    by_cases hy0 : y = 0
    · subst y
      exact ⟨0, hy, radial_zero F⟩
    have ht : ‖y‖ ∈ Ioc 0 r :=
      ⟨norm_pos_iff.mpr hy0, mem_closedBall_zero_iff.mp hy⟩
    obtain ⟨u, hu, he⟩ := (hb _ ht).surjOn (direction_mem hy0)
    have hu' : ‖‖y‖ • u‖ = ‖y‖ := by
      rw [norm_smul_of_nonneg (norm_nonneg _), mem_sphere_zero_iff_norm.mp hu, mul_one]
    refine ⟨‖y‖ • u, ?_, ?_⟩
    · rwa [mem_closedBall_zero_iff, hu', ← mem_closedBall_zero_iff]
    · rw [radial, hu', inv_smul_smul₀ ht.1.ne', he, smul_inv_smul₀ ht.1.ne']

omit [NormedSpace ℝ E] in
/-- Closed subsets of the compact domain have closed images. This gives
relative continuity of the inverse on the entire closed ball. -/
private theorem continuousOn_inverse {s : Set E} {f : E → E} (hs : IsCompact s)
    (hc : ContinuousOn f s) (hb : BijOn f s s) :
    ContinuousOn (Function.invFunOn f s) s := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (s ∩ t), ((hs.inter_right ht).image_of_continuousOn
    (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    exact ⟨⟨_, ⟨hb.surjOn.mapsTo_invFunOn hys, hy⟩, hb.invOn_invFunOn.2 hys⟩, hys⟩
  · rintro ⟨⟨x, ⟨hx, hxt⟩, rfl⟩, hys⟩
    exact ⟨show Function.invFunOn f s (f x) ∈ t by rwa [hb.invOn_invFunOn.1 hx], hys⟩

variable [FiniteDimensional ℝ E]

/-- On the open ball the extension is a homeomorphism onto the same ball.
No limit for the maps of the sphere as the radius shrinks is required. -/
theorem radial_ball_homeomorph
    (hc : ContinuousOn (Function.uncurry F) (Ioc 0 r ×ˢ sphere (0 : E) 1))
    (hb : ∀ t ∈ Ioc 0 r, BijOn (F t) (sphere (0 : E) 1) (sphere (0 : E) 1)) :
    ∃ e : OpenPartialHomeomorph E E, e.source = ball (0 : E) r ∧
      e.target = ball (0 : E) r ∧ EqOn e (radial F) (ball (0 : E) r) := by
  let s := closedBall (0 : E) r
  let b := ball (0 : E) r
  let g := Function.invFunOn (radial F) s
  have hbs : b ⊆ s := ball_subset_closedBall
  have hcont := continuousOn_radial hc hb
  have hbij := bijOn_radial hb
  have hmaps : MapsTo (radial F) b b := by
    intro x hx
    rw [mem_ball_zero_iff, norm_radial hb (hbs hx)]
    exact mem_ball_zero_iff.mp hx
  have hback : MapsTo g b b := by
    intro y hy
    have hgy : g y ∈ s := hbij.surjOn.mapsTo_invFunOn (hbs hy)
    have he : radial F (g y) = y := hbij.invOn_invFunOn.2 (hbs hy)
    rw [mem_ball_zero_iff, ← norm_radial hb hgy, he]
    exact mem_ball_zero_iff.mp hy
  let e : OpenPartialHomeomorph E E := {
    toFun := radial F
    invFun := g
    source := b
    target := b
    map_source' := hmaps
    map_target' := hback
    left_inv' := fun _ hx => hbij.invOn_invFunOn.1 (hbs hx)
    right_inv' := fun _ hy => hbij.invOn_invFunOn.2 (hbs hy)
    continuousOn_toFun := hcont.mono hbs
    continuousOn_invFun :=
      (continuousOn_inverse (isCompact_closedBall _ _) hcont hbij).mono hbs
    open_source := isOpen_ball
    open_target := isOpen_ball }
  exact ⟨e, rfl, rfl, fun _ _ => rfl⟩

/-- A continuous family of angular bijections on the positive radii
extends across the center, fixing it. -/
theorem exists_radial_homeomorph (hr : 0 < r)
    (hc : ContinuousOn (Function.uncurry F) (Ioc 0 r ×ˢ sphere (0 : E) 1))
    (hb : ∀ t ∈ Ioc 0 r, BijOn (F t) (sphere (0 : E) 1) (sphere (0 : E) 1)) :
    ∃ e : OpenPartialHomeomorph E E, e.source = ball (0 : E) r ∧ e 0 = 0 ∧
      ∀ x ∈ ball (0 : E) r, x ≠ 0 → e x = ‖x‖ • F ‖x‖ (‖x‖⁻¹ • x) := by
  obtain ⟨e, hs, _, he⟩ := radial_ball_homeomorph hc hb
  exact ⟨e, hs, (he (mem_ball_self hr)).trans (radial_zero F), fun _ hx _ => he hx⟩

end Quadrisecants.Polar
