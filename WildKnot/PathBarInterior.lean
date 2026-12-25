module

public import WildKnot.Exterior
public import WildKnot.TubeLiftWinding

@[expose] public section

/-!
# The interior of the standard solid torus

The radial coordinate gives a direct inverse in the transverse disk. In a
fixed meridional plane, a point on the boundary of that disk cannot be an
interior point of the solid torus.
-/

namespace WildKnot.Standard
open Topology Set Filter TubeLift
noncomputable section

/-- The same radial formula as the standard chart, on the entire transverse plane. -/
def pointAt (u : Angle) (z : ℂ) : ℂ × ℝ :=
  (((1 + z.re / 2 : ℝ) : ℂ) * (Placement.param.symm u).val,z.im / 2)

theorem pointAt_continuous (u : Angle) : Continuous (pointAt u) := by
  unfold pointAt
  fun_prop

def diskCoordinate (p : ℂ × ℝ) : ℂ := (2 : ℝ) • offset p

theorem diskCoordinate_continuous : Continuous diskCoordinate :=
  continuous_offset.const_smul (2 : ℝ)

theorem diskCoordinate_pointAt (u : Angle) {z : ℂ} (h : 0 < 1 + z.re / 2) :
    diskCoordinate (pointAt u z) = z := by
  apply Complex.ext
  · rw [diskCoordinate,Complex.smul_re,smul_eq_mul,offset_re]
    change 2 * (‖((1 + z.re / 2 : ℝ) : ℂ) * (Placement.param.symm u).val‖ - 1) = _
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.le,Circle.norm_coe,mul_one]
    ring
  · rw [diskCoordinate,Complex.smul_im,smul_eq_mul,offset_im]
    change 2 * (z.im / 2) = _
    ring

@[simp] theorem diskCoordinate_chart (x : Solid) :
    diskCoordinate (chart x) = x.2.val :=
  diskCoordinate_pointAt x.1 (radius_pos x.2)

theorem chart_recover (p : ℂ × ℝ) (h : diskCoordinate p ∈ Metric.closedBall (0 : ℂ) 1) :
    ∃ x : Solid, chart x = p := by
  let z : Disk := ⟨diskCoordinate p,h⟩
  have hr : radius z = ‖p.1‖ := by
    change 1 + (diskCoordinate p).re / 2 = _
    rw [diskCoordinate,Complex.smul_re,smul_eq_mul,offset_re]
    ring
  have hn : p.1 ≠ 0 := norm_pos_iff.mp (hr ▸ radius_pos z)
  refine ⟨(Placement.param (phase p.1 hn),z),Prod.ext ?_ ?_⟩
  · change (radius z : ℂ) *
      (Placement.param.symm (Placement.param (phase p.1 hn))).val = _
    rw [hr,Homeomorph.symm_apply_apply,recover_phase]
  · change (diskCoordinate p).im / 2 = _
    rw [diskCoordinate,Complex.smul_im,smul_eq_mul,offset_im]
    ring

theorem range_chart :
    range chart = diskCoordinate ⁻¹' Metric.closedBall (0 : ℂ) 1 := by
  ext p
  refine ⟨?_,chart_recover p⟩
  rintro ⟨x,rfl⟩
  rw [mem_preimage,diskCoordinate_chart]
  exact x.2.property

theorem chart_mem_interior (x : Solid) :
    chart x ∈ interior (range chart) ↔ dist x.2 center < 1 := by
  rw [Subtype.dist_eq]
  change _ ↔ x.2.val ∈ Metric.ball (0 : ℂ) 1
  constructor
  · intro hi
    have h : ∀ᶠ z in 𝓝 x.2.val, pointAt x.1 z ∈ range chart :=
      (pointAt_continuous x.1).continuousAt (mem_interior_iff_mem_nhds.mp hi)
    have hp : ∀ᶠ z in 𝓝 x.2.val, 0 < 1 + z.re / 2 :=
      (isOpen_lt continuous_const (show Continuous fun z : ℂ => 1 + z.re / 2 from
        by fun_prop)).mem_nhds (radius_pos x.2)
    rw [← interior_closedBall _ one_ne_zero,mem_interior_iff_mem_nhds]
    filter_upwards [h,hp] with z hz hpos
    rw [range_chart,mem_preimage,diskCoordinate_pointAt x.1 hpos] at hz
    exact hz
  · intro h
    rw [range_chart]
    apply interior_maximal (preimage_mono Metric.ball_subset_closedBall)
      (Metric.isOpen_ball.preimage diskCoordinate_continuous)
    exact (mem_preimage.mpr (by rw [diskCoordinate_chart]; exact h))

end
end WildKnot.Standard

namespace WildKnot.Standard
open Topology Set Filter TubeLift

/-- In the interior of the fixed ambient chart the two notions of interior
agree, even for an arbitrary subset of the solid torus. -/
theorem chart_mem_interior_image {x : Solid} (hx : dist x.2 center < 1) (S : Set Solid) :
    chart x ∈ interior (chart '' S) ↔ x ∈ interior S := by
  rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds,
    chart_emb.toIsInducing.nhds_eq_comap,Filter.mem_comap]
  constructor
  · intro h
    exact ⟨chart '' S,h,(preimage_image_eq S chart_emb.injective).subset⟩
  · rintro ⟨U,hU,hUS⟩
    have h := mem_interior_iff_mem_nhds.mp ((chart_mem_interior x).mpr hx)
    apply mem_of_superset (inter_mem hU h)
    rw [← image_preimage_eq_inter_range]
    exact image_mono hUS

end WildKnot.Standard

namespace WildKnot.TubeLift.Tube
open Topology Set Standard

/-- An open covering projection preserves the interior criterion for a
lifted tube, even when the tube meets the ambient boundary. -/
theorem lift_interior_iff (P : Tube) {r : ℕ} (hr : 0 < r) (x : Solid) :
    P.lift r x ∈ interior (range (P.lift r)) ↔
      P.original (Lift.cover r x) ∈ interior (range P.original) := by
  let : NeZero r := ⟨hr.ne'⟩
  have ho : IsOpenMap (Lift.cover (Z := Disk) r) :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) r).isCoveringMap.isOpenMap.prodMap
      (show IsOpenMap (id : Disk → Disk) from fun s hs => by simpa using hs)
  have hc : Continuous (Lift.cover (Z := Disk) r) :=
    (continuous_fst.nsmul r).prodMk continuous_snd
  rw [P.full_preimage hr,← ho.preimage_interior_eq_interior_preimage hc,
    mem_preimage,P.projects hr]

end WildKnot.TubeLift.Tube
