import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Descending a change of radii to the ball

The projection of the compact cylinder onto the closed ball identifies
all points at height zero and is injective elsewhere. A homeomorphism
fixing the two end faces descends through this quotient. Applying the
same argument to its inverse gives an ambient change of coordinates
on the open ball. The last result specializes to maps preserving rays.
-/

namespace Quadrisecants.Regrade

open Set Metric

abbrev Cylinder (E : Type*) [NormedAddCommGroup E] (R : ℝ) :=
  ↥(sphere (0 : E) 1) × ↥(Icc (0 : ℝ) R)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}

noncomputable def point (p : Cylinder E R) : E := (p.2 : ℝ) • (p.1 : E)

theorem norm_point (p : Cylinder E R) : ‖point p‖ = (p.2 : ℝ) := by
  rw [point, norm_smul_of_nonneg p.2.property.1,
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

theorem point_mem (p : Cylinder E R) : point p ∈ closedBall (0 : E) R := by
  rw [mem_closedBall_zero_iff, norm_point]
  exact p.2.property.2

theorem continuous_point : Continuous (point : Cylinder E R → E) :=
  (continuous_subtype_val.comp continuous_snd).smul
    (continuous_subtype_val.comp continuous_fst)

/-- Coincident points of the ball either have the same polar coordinates
or both have zero radius. -/
theorem point_fiber {p q : Cylinder E R} (he : point p = point q) :
    p = q ∨ ((p.2 : ℝ) = 0 ∧ (q.2 : ℝ) = 0) := by
  have hr : (p.2 : ℝ) = (q.2 : ℝ) := by rw [← norm_point p, he, norm_point]
  by_cases h : (q.2 : ℝ) = 0
  · exact Or.inr ⟨hr.trans h, h⟩
  unfold point at he
  rw [hr] at he
  exact Or.inl (Prod.ext (Subtype.ext ((smul_right_inj h).mp he)) (Subtype.ext hr))

variable [Nontrivial E]

theorem point_surj {x : E} (hx : x ∈ closedBall (0 : E) R) :
    ∃ p : Cylinder E R, point p = x := by
  have hr := mem_closedBall_zero_iff.mp hx
  by_cases h : x = 0
  · subst x
    obtain ⟨u, hu⟩ : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    rw [norm_zero] at hr
    exact ⟨(⟨u, hu⟩, ⟨0, le_rfl, hr⟩), zero_smul ℝ u⟩
  have hn := norm_ne_zero_iff.mpr h
  have hu : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  exact ⟨(⟨_, hu⟩, ⟨‖x‖, norm_nonneg _, hr⟩), smul_inv_smul₀ hn x⟩

noncomputable def projection (p : Cylinder E R) : closedBall (0 : E) R :=
  ⟨point p, point_mem p⟩

variable [FiniteDimensional ℝ E]

theorem quotient_projection :
    Topology.IsQuotientMap (projection : Cylinder E R → closedBall (0 : E) R) := by
  refine .of_surjective_continuous ?_ (continuous_point.subtype_mk _)
  intro x
  obtain ⟨p, hp⟩ := point_surj x.property
  exact ⟨p, Subtype.ext hp⟩

/-- A continuous map fixing the bottom descends continuously over the
center. We take the identity outside the closed ball. -/
theorem descend {h : Cylinder E R → Cylinder E R} (hc : Continuous h)
    (h0 : ∀ p, (p.2 : ℝ) = 0 → h p = p) :
    ∃ f : E → E, ContinuousOn f (closedBall (0 : E) R) ∧
      ∀ p : Cylinder E R, f (point p) = point (h p) := by
  classical
  let f := fun x : E =>
    if hx : ∃ p : Cylinder E R, point p = x then point (h hx.choose) else x
  have hf (p : Cylinder E R) : f (point p) = point (h p) := by
    have hex : ∃ q : Cylinder E R, point q = point p := ⟨p, rfl⟩
    dsimp only [f]
    rw [dite_eq_left hex]
    rcases point_fiber hex.choose_spec with he | ⟨hq, hp⟩
    · rw [he]
    · rw [h0 _ hq, h0 _ hp]
      exact hex.choose_spec
  refine ⟨f, ?_, hf⟩
  rw [continuousOn_iff_continuous_domRestrict, (quotient_projection (E := E) (R := R)).continuous_iff]
  exact (continuous_point.comp hc).congr (fun p => (hf p).symm)

omit [FiniteDimensional ℝ E] in
private theorem maps_ball (H : Cylinder E R ≃ₜ Cylinder E R)
    (htop : ∀ p, (p.2 : ℝ) = R → H p = p)
    {f : E → E} (hf : ∀ p : Cylinder E R, f (point p) = point (H p)) :
    MapsTo f (ball (0 : E) R) (ball (0 : E) R) := by
  intro x hx
  obtain ⟨p, rfl⟩ := point_surj (ball_subset_closedBall hx)
  rw [mem_ball_zero_iff, norm_point] at hx
  rw [hf p, mem_ball_zero_iff, norm_point]
  refine lt_of_le_of_ne (H p).2.property.2 ?_
  intro h
  have he : H p = p := H.injective (htop (H p) h)
  rw [he] at h
  exact hx.ne h

/-- Descent actually needs no preservation of directions, just the two
end faces fixed pointwise. The formula holds up to the outer boundary. -/
theorem of_fixed_faces (hR : 0 < R) (H : Cylinder E R ≃ₜ Cylinder E R)
    (h0 : ∀ p, (p.2 : ℝ) = 0 → H p = p)
    (htop : ∀ p, (p.2 : ℝ) = R → H p = p) :
    ∃ e : OpenPartialHomeomorph E E, e.source = ball (0 : E) R ∧
      e.target = ball (0 : E) R ∧ e 0 = 0 ∧
      ∀ p : Cylinder E R, e (point p) = point (H p) := by
  have g0 (p : Cylinder E R) (hp : (p.2 : ℝ) = 0) : H.symm p = p := by
    apply H.injective
    rw [H.apply_symm_apply, h0 p hp]
  have gtop (p : Cylinder E R) (hp : (p.2 : ℝ) = R) : H.symm p = p := by
    apply H.injective
    rw [H.apply_symm_apply, htop p hp]
  obtain ⟨f, hcf, hf⟩ := descend H.continuous h0
  obtain ⟨g, hcg, hg⟩ := descend H.symm.continuous g0
  have hleft : LeftInvOn g f (ball (0 : E) R) := by
    intro x hx
    obtain ⟨p, rfl⟩ := point_surj (ball_subset_closedBall hx)
    rw [hf, hg, H.symm_apply_apply]
  have hright : RightInvOn g f (ball (0 : E) R) := by
    intro y hy
    obtain ⟨p, rfl⟩ := point_surj (ball_subset_closedBall hy)
    rw [hg, hf, H.apply_symm_apply]
  let e : OpenPartialHomeomorph E E := {
    toFun := f
    invFun := g
    source := ball (0 : E) R
    target := ball (0 : E) R
    map_source' := maps_ball H htop hf
    map_target' := maps_ball H.symm gtop hg
    left_inv' := hleft
    right_inv' := hright
    continuousOn_toFun := hcf.mono ball_subset_closedBall
    continuousOn_invFun := hcg.mono ball_subset_closedBall
    open_source := isOpen_ball
    open_target := isOpen_ball }
  refine ⟨e, rfl, rfl, ?_, hf⟩
  obtain ⟨p, hp⟩ := point_surj (mem_closedBall_self (x := (0 : E)) hR.le)
  have hp0 : (p.2 : ℝ) = 0 := by rw [← norm_point, hp, norm_zero]
  change f 0 = 0
  rw [← hp, hf, h0 p hp0]

/-- The fiber-preserving version uses just the radius values on the two
end faces. Direction preservation makes these pointwise fixed faces. -/
theorem exists_regrade (hR : 0 < R) (H : Cylinder E R ≃ₜ Cylinder E R)
    (hdir : ∀ p, (H p).1 = p.1)
    (h0 : ∀ p, (p.2 : ℝ) = 0 → ((H p).2 : ℝ) = 0)
    (htop : ∀ p, (p.2 : ℝ) = R → ((H p).2 : ℝ) = R) :
    ∃ e : OpenPartialHomeomorph E E, e.source = ball (0 : E) R ∧ e 0 = 0 ∧
      ∀ p : Cylinder E R, (p.2 : ℝ) < R →
        e ((p.2 : ℝ) • (p.1 : E)) = ((H p).2 : ℝ) • ((H p).1 : E) := by
  obtain ⟨e, hs, _, he, hf⟩ := of_fixed_faces hR H
    (fun p hp => Prod.ext (hdir p) (Subtype.ext ((h0 p hp).trans hp.symm)))
    (fun p hp => Prod.ext (hdir p) (Subtype.ext ((htop p hp).trans hp.symm)))
  exact ⟨e, hs, he, fun p _ => hf p⟩

end Quadrisecants.Regrade
