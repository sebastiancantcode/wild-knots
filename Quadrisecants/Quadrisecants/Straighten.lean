import Quadrisecants.Midpoint
import Quadrisecants.Diameter
import Quadrisecants.Polar

/-!
# Local straightening of an arc with prescribed radius

No derivative, tangent or limiting directions at the centre are needed.
The two directions may even converge to one another. First apply the
midpoint map, then a continuously varying orthogonal transformation.
-/

namespace Quadrisecants.Straighten

open Set Metric
open Quadrisecants.Wild Quadrisecants.Diameter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma isometry_sphere (g : E ≃ₗᵢ[ℝ] E) : BijOn g (sphere (0 : E) 1) (sphere (0 : E) 1) := by
  refine ⟨fun x hx => ?_,g.injective.injOn,fun y hy => ⟨g.symm y,?_,g.apply_symm_apply y⟩⟩
  · simpa only [mem_sphere_zero_iff_norm,g.norm_map] using hx
  · simpa only [mem_sphere_zero_iff_norm,g.symm.norm_map] using hy

set_option maxHeartbeats 1200000 in
theorem two_directions [LocallyCompactSpace E] {a b : ℝ → E} {B : ℝ} (hB : 0 < B)
    (ha : ContinuousOn a (Ioc 0 B)) (hb : ContinuousOn b (Ioc 0 B))
    (hu : ∀ t ∈ Ioc 0 B, ‖a t‖ = 1 ∧ ‖b t‖ = 1 ∧ a t ≠ b t) :
    ∃ H : ℝ → E → E,
      ContinuousOn (Function.uncurry H) (Ioc 0 B ×ˢ sphere (0 : E) 1) ∧
      (∀ t ∈ Ioc 0 B, BijOn (H t) (sphere (0 : E) 1) (sphere (0 : E) 1)) ∧
      ∀ t ∈ Ioc 0 B, H t (a t) = a B ∧ H t (b t) = -a B := by
  let T := Ioc 0 B
  let S := sphere (0:E) 1
  let M := fun t => Midpoint.F (a t) (b t)
  have hA (t : ℝ) (ht : t ∈ T) : a t ∈ S := mem_sphere_zero_iff_norm.mpr (hu t ht).1
  have hB' (t : ℝ) (ht : t ∈ T) : b t ∈ S := mem_sphere_zero_iff_norm.mpr (hu t ht).2.1
  have hM (t : ℝ) (ht : t ∈ T) : BijOn (M t) S S :=
    Midpoint.bijOn_F (hA t ht) (hB' t ht) (hu t ht).2.2
  have proj : ContinuousOn (Prod.fst : ℝ × E → ℝ) (T ×ˢ S) :=
    continuous_fst.continuousOn
  have hp : MapsTo (Prod.fst : ℝ × E → ℝ) (T ×ˢ S) T := fun _ h => h.1
  have cm : ContinuousOn (Function.uncurry M) (T ×ˢ S) :=
    Midpoint.continuousOn_F.comp
      ((ha.comp proj hp).prodMk ((hb.comp proj hp).prodMk continuous_snd.continuousOn))
      (fun x h => ⟨hA _ h.1,hB' _ h.1,(hu _ h.1).2.2,h.2⟩)
  let d := fun t => M t (a t)
  have cd : ContinuousOn d T :=
    cm.comp (continuousOn_id.prodMk ha) (fun _ h => ⟨h,hA _ h⟩)
  have hd (t : ℝ) (ht : t ∈ T) : ‖d t‖ = 1 :=
    mem_sphere_zero_iff_norm.mp ((hM t ht).mapsTo (hA _ ht))
  obtain ⟨G,cG,hG⟩ := Turns.moving_poles hB cd hd (hu B ⟨hB,le_rfl⟩).1
  refine ⟨fun t => G t ∘ M t, cG.comp (proj.prodMk cm) (fun x h => ⟨h.1,trivial⟩),
    fun t ht => (isometry_sphere (G t)).comp (hM t ht), ?_⟩
  intro t ht
  refine ⟨hG t ht,?_⟩
  change G t (Midpoint.F (a t) (b t) (b t)) = -a B
  rw [Midpoint.F_opposite, map_neg]
  exact congrArg Neg.neg (hG t ht)

variable [FiniteDimensional ℝ E]

theorem two_branches {a b : ℝ → E} {B : ℝ} {K : Set E} (hB : 0 < B)
    (hK : TwoBranches K a b B) (ha : ContinuousOn a (Ioc 0 B))
    (hb : ContinuousOn b (Ioc 0 B))
    (hu : ∀ t ∈ Ioc 0 B, ‖a t‖ = 1 ∧ ‖b t‖ = 1 ∧ a t ≠ b t) :
    FlatAt K 0 := by
  let := FiniteDimensional.proper ℝ E
  obtain ⟨H,hH,hj,hp⟩ := two_directions hB ha hb hu
  obtain ⟨e,hs,h0,he⟩ := Polar.exists_radial_homeomorph hB hH hj
  refine flat_of_poles hB hK (fun t h => (hu _ h).1) (fun t h => (hu _ h).2.1)
    e hs h0 ?_ (hu B ⟨hB,le_rfl⟩).1 ?_
  · intro x hx
    rw [hs] at hx
    by_cases hz : x = 0
    · rw [hz,h0]
    rw [he x hx hz]
    exact Polar.norm_radial hj (ball_subset_closedBall hx)
  · intro t ht
    have ht' : t ∈ Ioc 0 B := ⟨ht.1,ht.2.le⟩
    have act (x : E) (hx : ‖x‖ = 1) : e (t • x) = t • H t x := by
      have hn := size ht.1.le hx
      have hball : t • x ∈ ball (0:E) B := by
        rw [mem_ball,dist_zero_right,hn]; exact ht.2
      have hne : t • x ≠ 0 := norm_pos_iff.mp (hn.symm ▸ ht.1)
      rw [he _ hball hne,hn,inv_smul_smul₀ ht.1.ne']
    obtain ⟨h₁,h₂⟩ := hp t ht'
    rw [act _ (hu t ht').1,act _ (hu t ht').2.1,h₁,h₂]
    exact ⟨rfl,rfl⟩

theorem radial_arc {γ : ℝ → E} {B : ℝ} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h : ∀ t ∈ Icc (-B) B, ‖γ t‖ = |t|) :
    FlatAt (γ '' Icc (-B) B) 0 := by
  obtain ⟨ha,hb,hu⟩ := directions hB hc hi h
  exact two_branches hB (radial_branches hB h) ha hb hu

end Quadrisecants.Straighten

