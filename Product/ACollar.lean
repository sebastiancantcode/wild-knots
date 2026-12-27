module

public import Product.Charts

@[expose] public section

/-! Compression of a product of the complement of the vertical axis
with any compact space. In logarithmic radius and height coordinates,
we clamp to a large square without changing the angular coordinate. -/

namespace WildKnot.Charts
open Set Topology unitInterval
noncomputable section

variable {E : Type} [TopologicalSpace E]

/-- Outside any compact subset one can cut off the ends, fixing the angular
coordinate throughout the motion. No moving point meets the given compact set. -/
def Compressible (B : Set E) (a : E → Angle) : Prop :=
  ∀ S ⊆ B, IsCompact S → ∃ T ⊆ B, IsCompact T ∧ ∃ H : C(I × ↥B,↥B),
    (∀ x, H (0,x) = x) ∧ (∀ x, (H (1,x)).val ∈ T) ∧
    (∀ t x, a (H (t,x)).val = a x.val) ∧ (∀ t x, (H (t,x)).val ∈ S → H (t,x) = x)

namespace Collar
open WildKnot.AngularAxis (standard)

def polar : ↥standard.domain ≃ₜ (Circle × (ℝ × ℝ)) where
  toFun x := (Standard.phase x.val.1 x.property, Real.log ‖x.val.1‖, x.val.2)
  invFun x := ⟨((Real.exp x.2.1 : ℂ) * x.1.val,x.2.2),mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') (Circle.coe_ne_zero _)⟩
  left_inv x := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (Real.exp (Real.log ‖x.val.1‖) : ℂ) * (Standard.phase x.val.1 x.property).val = _
    rw [Real.exp_log (norm_pos_iff.mpr (show x.val.1 ≠ 0 from x.property))]
    exact Standard.recover_phase _ x.property
  right_inv x := by
    apply Prod.ext
    · exact Standard.phase_unique (Real.exp_pos x.2.1) x.1
        (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos x.2.1).ne')
          (Circle.coe_ne_zero _)) rfl
    refine Prod.ext ?_ rfl
    change Real.log ‖(Real.exp x.2.1 : ℂ) * x.1.val‖ = x.2.1
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg
      (Real.exp_pos _).le,Real.log_exp]
  continuous_toFun := (Standard.continuous_phase continuous_subtypeVal.fst
    (fun x : ↥standard.domain => x.property)).prodMk
      ((continuous_subtypeVal.fst.norm.log
        (fun x : ↥standard.domain => norm_ne_zero_iff.mpr x.property)).prodMk continuous_subtypeVal.snd)
  continuous_invFun := by fun_prop

theorem polar_angle (x : ↥standard.domain) : standard.angle x.val = Placement.param (polar x).1 := by
  change Placement.param (WildKnot.AngularAxis.direction x.val.1) = _
  rw [WildKnot.AngularAxis.dir_eq (show x.val.1 ≠ 0 from x.property)]
  rfl

def slide (R : ℝ) (t : I) (x : ℝ) : ℝ :=
  (1 - t.val) * x + t.val * max (-R) (min R x)

theorem slide_zero (R x : ℝ) : slide R 0 x = x := by simp [slide]

theorem slide_one {R : ℝ} (h : 0 ≤ R) (x : ℝ) : slide R 1 x ∈ Icc (-R) R := by
  simp [slide,h]

theorem stationary {R : ℝ} (t : I) (x : ℝ) (h : |slide R t x| < R) :
    slide R t x = x := by
  have hr := (abs_nonneg _).trans_lt h
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  unfold slide at *
  rcases le_total R x with hx | hx
  · rw [min_eq_left hx, max_eq_right (by linarith : -R ≤ R)] at hu
    nlinarith [t.property.2]
  rw [min_eq_right hx] at *
  rcases le_total x (-R) with hh | hh
  · rw [max_eq_left hh] at hl
    nlinarith [t.property.2]
  rw [max_eq_right hh]
  ring

variable {F : Type} [TopologicalSpace F] [CompactSpace F]

theorem product {B : Set E} {a : E → Angle} (e : (↥standard.domain × F) ≃ₜ ↥B)
    (ha : ∀ x, a (e x).val = standard.angle x.1.val) :
    Compressible B a := by
  intro S hs hc
  let : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let d : ↥B ≃ₜ ((Circle × (ℝ × ℝ)) × F) :=
    e.symm.trans (polar.prodCongr (Homeomorph.refl F))
  let v (x : ↥B) := (d x).1.2
  have vc : Continuous v := d.continuous.fst.snd
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (vc.comp (ContinuousMap.inclusion hs).continuous).continuousOn
  let R := max C 0 + 1
  have hR : 0 ≤ R := by unfold R; linarith [le_max_right C 0]
  let U : Set ((Circle × (ℝ × ℝ)) × F) :=
    (univ ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) ×ˢ univ
  have hu : IsCompact U :=
    (isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_univ
  let T := (fun z => (d.symm z).val) '' U
  have ht : IsCompact T := hu.image (continuous_subtypeVal.comp d.symm.continuous)
  let H : C(I × ↥B,↥B) := ⟨fun z => d.symm
    (((d z.2).1.1,slide R z.1 (v z.2).1,slide R z.1 (v z.2).2),(d z.2).2),
    by unfold slide; fun_prop⟩
  have dh (t : I) (x : ↥B) : d (H (t,x)) =
      (((d x).1.1,slide R t (v x).1,slide R t (v x).2),(d x).2) :=
    d.apply_symm_apply _
  have ah (x : ↥B) : a x.val = Placement.param (d x).1.1 := by
    exact (congrArg (fun y : ↥B => a y.val) (e.apply_symm_apply x).symm).trans
      ((ha _).trans (polar_angle _))
  refine ⟨T, image_subset_iff.mpr (fun z _ => (d.symm z).property), ht, H, ?_, ?_, ?_, ?_⟩
  · intro x
    apply d.injective
    rw [dh,slide_zero,slide_zero]
  · intro x
    refine ⟨d (H (1,x)),?_,congrArg Subtype.val (d.symm_apply_apply _)⟩
    rw [dh]
    exact ⟨⟨trivial, slide_one hR _, slide_one hR _⟩,trivial⟩
  · intro t x
    rw [ah,ah,dh]
  · intro t x hx
    have hb : ‖v (H (t,x))‖ ≤ C := hC ⟨_,hx⟩ trivial
    have h : ‖v (H (t,x))‖ < R := hb.trans_lt (by unfold R; linarith [le_max_left C 0])
    unfold v at h
    rw [dh,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at h
    apply d.injective
    rw [dh, stationary t (v x).1 h.1, stationary t (v x).2 h.2]

end Collar
end
end WildKnot.Charts
