import Quadrisecants.ClockCircle
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Separation.Hausdorff

/-!
# Extending a monotone boundary parametrization across the disk

At radius r interpolate between the identity and the given clock with
weights 1-r and r. Away from the boundary the resulting clock is strictly
increasing. Descent from the compact square handles both the centre and
the identification of the angular endpoints.
-/

noncomputable section
namespace Quadrisecants.Reclock

open Set Metric
open scoped unitInterval

private def point (r t : I) : ℂ := (r : ℝ) • θ t

private theorem continuous_point : Continuous (Function.uncurry point) :=
  continuous_fst.subtype_val.smul (continuous_θ.comp continuous_snd)

@[simp] private theorem norm_point (r t : I) : ‖point r t‖ = (r : ℝ) := by
  rw [point, norm_smul_of_nonneg r.2.1, norm_θ, mul_one]

@[simp] private theorem point_one (t : I) : point 1 t = θ t := by simp [point]

private theorem point_surj (z : ℂ) (hz : z ∈ closedBall 0 1) : ∃ r t : I, point r t = z := by
  by_cases h : z = 0
  · exact ⟨0,0,by simp [point,h]⟩
  have hn : NormedSpace.normalize z ∈ sphere 0 1 :=
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h)
  obtain ⟨t, ht⟩ := range_θ.symm.subset hn
  refine ⟨⟨‖z‖,norm_nonneg _,mem_closedBall_zero_iff.mp hz⟩,t,?_⟩
  change ‖z‖ • θ t = z
  rw [ht, NormedSpace.norm_smul_normalize]

private theorem point_eq {r s t u : I} :
    point r t = point s u ↔ r = s ∧ (r = 0 ∨ θ t = θ u) := by
  constructor
  · intro e
    have er : r = s := Subtype.ext (by rw [← norm_point r t, e, norm_point])
    subst s
    refine ⟨rfl, or_iff_not_imp_left.mpr fun h ↦ ?_⟩
    exact (smul_right_inj (unitInterval.coe_ne_zero.mpr h)).mp e
  · rintro ⟨rfl, rfl | h⟩
    · simp [point]
    · rw [point, point, h]

private def blend (c : I → I) (r t : I) : I := Icc.convexComb t (c t) r

variable {c : I → I}

private theorem continuous_blend (hc : Continuous c) :
    Continuous (Function.uncurry (blend c)) :=
  Icc.continuous_convexComb_prod.comp
    (continuous_snd.prodMk ((hc.comp continuous_snd).prodMk continuous_fst))

private theorem blend_strict (hm : Monotone c) {r : I} (hr : r < 1) :
    StrictMono (blend c r) := by
  intro t u h
  rw [← Subtype.coe_lt_coe]
  simp only [blend, Icc.coe_convexComb]
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left h (sub_pos.mpr (unitInterval.coe_lt_one.mpr hr)))
    (mul_le_mul_of_nonneg_left (hm h.le) r.2.1)

private theorem blend_surj (hc : Continuous c) (h0 : c 0 = 0) (h1 : c 1 = 1) (r : I) :
    Function.Surjective (blend c r) := by
  have h : Continuous (blend c r) :=
    (continuous_blend hc).comp (continuous_const.prodMk continuous_id)
  intro t
  apply intermediate_value_univ 0 1 h
  simp only [blend, h0, h1, Icc.convexComb_eq]
  exact ⟨bot_le, le_top⟩

private theorem descend (hc : Continuous c) (h0 : c 0 = 0) (h1 : c 1 = 1) :
    ∃ Q : ℂ → ℂ, ContinuousOn Q (closedBall 0 1) ∧
      ∀ r t : I, Q (point r t) = point r (blend c r t) := by
  classical
  choose! rad time he using point_surj
  let Q (z : ℂ) := point (rad z) (blend c (rad z) (time z))
  have mem (r t : I) : point r t ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, norm_point]
    exact r.2.2
  have eval (r t : I) : Q (point r t) = point r (blend c r t) := by
    obtain ⟨er, eh⟩ := point_eq.mp (he _ (mem r t))
    unfold Q
    rw [er]
    apply point_eq.mpr
    refine ⟨rfl, eh.imp (fun h ↦ er.symm.trans h) ?_⟩
    intro h
    rw [θ_eq_iff] at h ⊢
    rcases h with h | ⟨h,h'⟩ | ⟨h,h'⟩
    · exact .inl (congrArg _ h)
    · exact .inr (.inl (by rw [h,h']; simp [blend,h0,h1]))
    · exact .inr (.inr (by rw [h,h']; simp [blend,h0,h1]))
  let proj : I × I → closedBall (0 : ℂ) 1 := fun p ↦ ⟨point p.1 p.2, mem _ _⟩
  have quotient : Topology.IsQuotientMap proj := by
    refine .of_surjective_continuous ?_ (continuous_point.subtype_mk _)
    exact fun z ↦ ⟨(rad z, time z), Subtype.ext (he _ z.2)⟩
  refine ⟨Q, ?_, eval⟩
  rw [continuousOn_iff_continuous_domRestrict, quotient.continuous_iff]
  exact (continuous_point.comp (continuous_fst.prodMk (continuous_blend hc))).congr
    fun p ↦ (eval p.1 p.2).symm

theorem clock_disk (hc : Continuous c) (hm : Monotone c) (h0 : c 0 = 0) (h1 : c 1 = 1) :
    ∃ Q : ℂ → ℂ, ContinuousOn Q (closedBall 0 1) ∧ InjOn Q (ball 0 1) ∧
      Q '' ball 0 1 = ball 0 1 ∧ MapsTo Q (sphere 0 1) (sphere 0 1) ∧
      ∀ t : I, Q (θ t) = θ (c t) := by
  obtain ⟨Q, hQ, eval⟩ := descend hc h0 h1
  have normQ (z) (hz : z ∈ closedBall 0 1) : ‖Q z‖ = ‖z‖ := by
    obtain ⟨r,t,rfl⟩ := point_surj z hz
    rw [eval, norm_point, norm_point]
  refine ⟨Q, hQ, ?_, Subset.antisymm ?_ ?_, ?_, ?_⟩
  · intro z hz w hw e
    obtain ⟨r,t,rfl⟩ := point_surj z (ball_subset_closedBall hz)
    obtain ⟨s,u,rfl⟩ := point_surj w (ball_subset_closedBall hw)
    rw [eval, eval, point_eq] at e
    obtain ⟨rfl, eh⟩ := e
    rw [point_eq]
    refine ⟨rfl, eh.imp_right ?_⟩
    rw [mem_ball_zero_iff, norm_point] at hz
    have hi := (blend_strict hm (r := r) hz).injective
    have e0 : blend c r 0 = 0 := by simp [blend,h0]
    have e1 : blend c r 1 = 1 := by simp [blend,h1]
    rw [θ_eq_iff, θ_eq_iff]
    rintro (h | ⟨h,h'⟩ | ⟨h,h'⟩)
    · exact .inl (hi h)
    · exact .inr (.inl ⟨hi (h.trans e0.symm), hi (h'.trans e1.symm)⟩)
    · exact .inr (.inr ⟨hi (h.trans e1.symm), hi (h'.trans e0.symm)⟩)
  · rintro _ ⟨z,hz,rfl⟩
    rwa [mem_ball_zero_iff, normQ _ (ball_subset_closedBall hz), ← mem_ball_zero_iff]
  · intro z hz
    obtain ⟨r,t,rfl⟩ := point_surj z (ball_subset_closedBall hz)
    obtain ⟨u,hu⟩ := blend_surj hc h0 h1 r t
    refine ⟨point r u, ?_, by rw [eval,hu]⟩
    rwa [mem_ball_zero_iff, norm_point, ← norm_point r t, ← mem_ball_zero_iff]
  · intro z hz
    rw [mem_sphere_zero_iff_norm, normQ _ (sphere_subset_closedBall hz)]
    exact mem_sphere_zero_iff_norm.mp hz
  · intro t
    simpa only [point_one, blend, Icc.convexComb_one] using eval 1 t

end Quadrisecants.Reclock
