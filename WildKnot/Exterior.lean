module

public import WildKnot.Standard

@[expose] public section

/-!
# The standard two-component complement

Remove the round circle and the vertical axis in ℂ × ℝ. A point of the
complement has two well-defined circle coordinates, the argument about the
axis and the angle about the core in a meridian half-plane. Their common
fibers are open intervals. We give a strong deformation retraction onto the
boundary of the standard tube that preserves both coordinates at every time.
-/

open Topology Set unitInterval

namespace WildKnot.Standard
noncomputable section

/-- Signed distance from the unit cylinder and height, as one complex coordinate. -/
def offset (p : ℂ × ℝ) : ℂ :=
  ((‖p.1‖ - 1 : ℝ) : ℂ) + (p.2 : ℂ) * Complex.I

@[simp] theorem offset_re (p : ℂ × ℝ) : (offset p).re = ‖p.1‖ - 1 := by simp [offset]

@[simp] theorem offset_im (p : ℂ × ℝ) : (offset p).im = p.2 := by simp [offset]

theorem continuous_offset : Continuous offset := by unfold offset; fun_prop

theorem offset_zero (p : ℂ × ℝ) : offset p = 0 ↔ p ∈ Set.range roundCircle := by
  constructor
  · intro h
    have hr : ‖p.1‖ = 1 := by
      have hr := congrArg Complex.re h
      rw [offset_re, Complex.zero_re] at hr
      exact sub_eq_zero.mp hr
    have hi : p.2 = 0 := by rw [← offset_im p, h, Complex.zero_im]
    have hn : p.1 ∈ Metric.sphere (0 : ℂ) 1 := by rw [Metric.mem_sphere, dist_zero_right, hr]
    exact ⟨⟨p.1,hn⟩,Prod.ext rfl hi.symm⟩
  · rintro ⟨z,rfl⟩
    change offset (z.val,0) = 0
    simp [offset]

abbrev Exterior := {p : ℂ × ℝ // p.1 ≠ 0 ∧ offset p ≠ 0}

theorem exterior_iff {L : Curves} (hL : Set.range L = Set.range roundCircle) (p : ℂ × ℝ) :
    (p.1 ≠ 0 ∧ offset p ≠ 0) ↔ p.1 ≠ 0 ∧ p ∉ Set.range L := by
  rw [hL, ← offset_zero]

/-- Normalize a nonzero complex number. -/
def phase (w : ℂ) (h : w ≠ 0) : Circle :=
  ⟨w / (‖w‖ : ℂ), by
    change w / (‖w‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr h)]⟩

theorem continuous_phase {X : Type*} [TopologicalSpace X] {f : X → ℂ} (hc : Continuous f)
    (hn : ∀ x, f x ≠ 0) : Continuous (fun x => phase (f x) (hn x)) := by
  unfold phase
  apply Continuous.subtype_mk
  exact hc.div (Complex.continuous_ofReal.comp hc.norm)
    (fun x => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn x)))

theorem recover_phase (w : ℂ) (h : w ≠ 0) : (‖w‖ : ℂ) * (phase w h).val = w :=
  mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))

theorem phase_unique {r : ℝ} (hr : 0 < r) (z : Circle) {w : ℂ} (hw : w ≠ 0)
    (he : w = (r : ℂ) * z.val) : phase w hw = z := by
  have hn : ‖w‖ = r := by
    rw [he, norm_mul, Circle.norm_coe, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
  apply Subtype.ext
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
  exact (show (r : ℂ) * (phase w hw).val = w by rw [← hn, recover_phase]).trans he

def angles : C(Exterior, Circle × Circle) where
  toFun x := (phase x.val.1 x.property.1, phase (offset x.val) x.property.2)
  continuous_toFun := (continuous_phase continuous_subtypeVal.fst
    (fun x : Exterior => x.property.1)).prodMk
    (continuous_phase (continuous_offset.comp continuous_subtypeVal) (fun x => x.property.2))

def ray (u : Circle × Circle) (r : ℝ) : ℂ × ℝ :=
  (((1 + r * u.2.val.re : ℝ) : ℂ) * u.1.val, r * u.2.val.im)

theorem offset_ray (u : Circle × Circle) (r : ℝ) (h : 0 < 1 + r * u.2.val.re) :
    offset (ray u r) = (r : ℂ) * u.2.val := by
  apply Complex.ext
  · rw [offset_re]
    rw [ray, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.le]
    simp
  · simp [ray]

def atRadius (u : Circle × Circle) (r : ℝ) (hr : 0 < r) (h : 0 < 1 + r * u.2.val.re) :
    Exterior :=
  ⟨ray u r, mul_ne_zero (Complex.ofReal_ne_zero.mpr h.ne') (Circle.coe_ne_zero _),
    by
      rw [offset_ray u r h]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero _)⟩

theorem angles_radius (u : Circle × Circle) (r : ℝ) (hr : 0 < r)
    (h : 0 < 1 + r * u.2.val.re) : angles (atRadius u r hr h) = u :=
  Prod.ext (phase_unique h _ (atRadius u r hr h).property.1 rfl)
    (phase_unique hr _ (atRadius u r hr h).property.2 (offset_ray u r h))

theorem half_valid (u : Circle × Circle) : 0 < 1 + 1/2 * u.2.val.re := by
  have h := Complex.abs_re_le_norm u.2.val
  rw [Circle.norm_coe] at h
  linarith [(abs_le.mp h).1]

def torus : C(Circle × Circle,Exterior) where
  toFun u := atRadius u (1/2) (by norm_num) (half_valid u)
  continuous_toFun := by unfold atRadius ray; fun_prop

@[simp] theorem angles_torus (u : Circle × Circle) : angles (torus u) = u :=
  angles_radius u (1/2) (by norm_num) (half_valid u)

theorem torus_emb : IsEmbedding torus :=
  (torus.continuous.isClosedEmbedding (Function.LeftInverse.injective angles_torus)).isEmbedding

def unitFiber (u : Circle) : Disk := ⟨u.val, by simp [Metric.mem_closedBall]⟩

theorem torus_chart (u : Circle × Circle) :
    (torus u).val = chart (Placement.param u.1, unitFiber u.2) := by
  change ray u (1/2) =
    ((radius (unitFiber u.2) : ℂ) * (Placement.param.symm (Placement.param u.1)).val,
      (unitFiber u.2).val.im / 2)
  simp only [ray, radius, unitFiber, Homeomorph.symm_apply_apply]
  simp [div_eq_mul_inv,mul_comm]

/-- Radius measured in a meridional half-plane. -/
def transverse : C(Exterior, ℝ) where
  toFun x := ‖offset x.val‖
  continuous_toFun := (continuous_offset.comp continuous_subtypeVal).norm

theorem transverse_pos (x : Exterior) : 0 < transverse x := norm_pos_iff.mpr x.property.2

theorem transpose_re (x : Exterior) :
    1 + transverse x * (angles x).2.val.re = ‖x.val.1‖ := by
  have h : (transverse x : ℂ) * (angles x).2.val = offset x.val :=
    recover_phase _ x.property.2
  have h' := congrArg Complex.re h
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    offset_re] at h'
  rw [h']
  ring

theorem transpose_im (x : Exterior) :
    transverse x * (angles x).2.val.im = x.val.2 := by
  have h : (transverse x : ℂ) * (angles x).2.val = offset x.val :=
    recover_phase _ x.property.2
  simpa using congrArg Complex.im h

theorem transverse_valid (x : Exterior) :
    0 < 1 + transverse x * (angles x).2.val.re := by
  rw [transpose_re]
  exact norm_pos_iff.mpr x.property.1

theorem ray_original (x : Exterior) : ray (angles x) (transverse x) = x.val := by
  rw [ray, transpose_re, transpose_im]
  exact Prod.ext (recover_phase _ x.property.1) rfl

@[simp] theorem transverse_torus (u : Circle × Circle) : transverse (torus u) = 1/2 := by
  change ‖offset (ray u (1/2))‖ = 1/2
  rw [offset_ray _ _ (half_valid _), norm_mul, Complex.norm_real, Circle.norm_coe,
      Real.norm_of_nonneg (by norm_num), mul_one]

def interpolate (t : I) (x : Exterior) : ℝ :=
  (1 - t.val) * transverse x + t.val * (1/2)

theorem interpolate_pos (t : I) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < (1-t.val) * a + t.val * b := by
  rcases (unitInterval.le_one t).eq_or_lt with h|h
  · simpa [h] using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha)
      (mul_nonneg (unitInterval.nonneg t) hb.le)

theorem interpolate_valid (t : I) (x : Exterior) :
    0 < 1 + interpolate t x * (angles x).2.val.re := by
  have h := interpolate_pos t (transverse_valid x) (half_valid (angles x))
  unfold interpolate
  linarith

def move : C(I × Exterior, Exterior) where
  toFun p := atRadius (angles p.2) (interpolate p.1 p.2)
    (interpolate_pos p.1 (transverse_pos p.2) (by norm_num)) (interpolate_valid p.1 p.2)
  continuous_toFun := by unfold atRadius ray interpolate; fun_prop

theorem move_zero (x : Exterior) : move (0,x) = x := by
  apply Subtype.ext
  change ray (angles x) (interpolate 0 x) = x.val
  simp [interpolate,ray_original]

theorem move_one (x : Exterior) : move (1,x) = torus (angles x) := by
  apply Subtype.ext
  change ray (angles x) (interpolate 1 x) = ray (angles x) (1/2)
  simp [interpolate]

theorem move_fixes (t : I) (u : Circle × Circle) : move (t,torus u) = torus u := by
  apply Subtype.ext
  change ray (angles (torus u)) (interpolate t (torus u)) = ray u (1/2)
  rw [angles_torus, interpolate, transverse_torus]
  congr 1
  ring

theorem move_angles (t : I) (x : Exterior) : angles (move (t,x)) = angles x :=
  angles_radius (angles x) (interpolate t x)
    (interpolate_pos t (transverse_pos x) (by norm_num)) (interpolate_valid t x)

/-- Strong deformation retraction onto the boundary of the standard tube.
The retraction preserves the meridian and axis angles by 'move_angles'. -/
def deformation : ContinuousMap.HomotopyRel (ContinuousMap.id Exterior)
    (torus.comp angles) (Set.range torus) where
  toContinuousMap := move
  map_zero_left := move_zero
  map_one_left := move_one
  prop' t := by
    rintro _ ⟨u,rfl⟩
    exact move_fixes t u

theorem torus_equivalence :
    angles.comp torus = ContinuousMap.id (Circle × Circle) ∧
      (ContinuousMap.id Exterior).Homotopic (torus.comp angles) :=
  ⟨ContinuousMap.ext angles_torus, ⟨deformation.toHomotopy⟩⟩

end
end WildKnot.Standard
