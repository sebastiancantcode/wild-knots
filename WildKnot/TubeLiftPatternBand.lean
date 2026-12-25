module

public import WildKnot.TubeLiftPatternOpen

@[expose] public section

/-!
# Retraction of the open overlap to the middle torus
-/

namespace WildKnot.TubeLift.Collar
open Framing Topology Set unitInterval
noncomputable section

variable (s : Stage) {U : Set (ℂ × ℝ)}

def unpack (h : U ⊆ range s.chart) : C(↥U,Solid) :=
  ⟨fun x => s.emb.toHomeomorph.symm ⟨x.val,h x.property⟩,
    s.emb.toHomeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩

@[simp] theorem chart_unpack (h : U ⊆ range s.chart) (x : U) :
    s.chart (unpack s h x) = x.val :=
  congrArg Subtype.val (s.emb.toHomeomorph.apply_symm_apply ⟨x.val,h x.property⟩)

theorem band_in : band s ⊆ range s.chart := fun _ hx => interior_subset hx.1

abbrev coords := unpack s (band_in s)

theorem coord_bounds (x : band s) :
    3/4 < ‖(coords s x).2.val‖ ∧ ‖(coords s x).2.val‖ < 1 :=
  (in_band s _).mp (by rw [coords,chart_unpack]; exact x.property)

theorem coord_ne (x : band s) : (coords s x).2.val ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans (coord_bounds s x).1)

def orient : C(↥(band s),Boundary) :=
  ⟨fun p => ⟨radial 1 (coords s p), terminal (coord_ne s p)⟩,
    (radial_cont continuous_const (coords s).continuous (coord_ne s)).subtype_mk _⟩

def sectionMid : C(Boundary,↥(band s)) :=
  ⟨fun p => ⟨s.chart (middle p),(in_band s _).mpr (by rw [norm_middle]; norm_num)⟩,
    (s.chart.continuous.comp middle.continuous).subtype_mk _⟩

@[simp] theorem orient_mid (x : Boundary) : orient s (sectionMid s x) = x := by
  have he : coords s (sectionMid s x) = middle x :=
    s.emb.injective (chart_unpack s _ _)
  refine Subtype.ext ?_
  change radial 1 (coords s (sectionMid s x)) = _
  rw [he]
  refine Prod.ext rfl (Subtype.ext ?_)
  change factor 1 (middle x).2 • (middle x).2.val = x.val.2.val
  rw [factor,norm_middle,Set.Icc.coe_one,sub_self,zero_add]
  change _ • ((7/8:ℝ) • x.val.2.val) = _
  rw [smul_smul,show (1/(7/8:ℝ))*(7/8) = 1 by norm_num,one_smul]

def radius (p : I × ↥(band s)) : ℝ :=
  (1-p.1.val)*‖(coords s p.2).2.val‖ + p.1.val*(7/8)

theorem radius_bounds (p : I × ↥(band s)) : 3/4 < radius s p ∧ radius s p < 1 := by
  obtain ⟨hl,hu⟩ := coord_bounds s p.2
  have h := sub_nonneg.mpr p.1.property.2
  unfold radius
  rcases p.1.property.1.eq_or_lt with e|e
  · rw [← e,sub_zero,one_mul,zero_mul,add_zero]
    exact ⟨hl,hu⟩
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl.le h,mul_le_mul_of_nonneg_left hu.le h]

theorem radius_mem (p : I × ↥(band s)) : 0 ≤ radius s p ∧ radius s p ≤ 1 :=
  ⟨(by norm_num : (0:ℝ) < 3/4).le.trans (radius_bounds s p).1.le,(radius_bounds s p).2.le⟩

def track : C(I × ↥(band s),↥(band s)) where
  toFun p := ⟨s.chart (atRadius (radius s p) (radius_mem s p) (orient s p.2)),
    (in_band s _).mpr (by rw [norm_atRadius]; exact radius_bounds _ _)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply s.chart.continuous.comp
    have h : Continuous (radius s) := by unfold radius; fun_prop
    exact (((orient s).continuous.comp continuous_snd).subtypeVal.fst).prodMk
      ((h.smul (continuous_subtypeVal.comp
        (((orient s).continuous.comp continuous_snd).subtypeVal.snd))).subtype_mk _)

theorem track_initial (x : band s) : track s (0,x) = x := by
  apply Subtype.ext
  refine (congrArg s.chart ?_).trans (chart_unpack s (band_in s) x)
  refine Prod.ext rfl (Subtype.ext ?_)
  change radius s (0,x) • (factor 1 (coords s x).2 • (coords s x).2.val) = _
  simp [radius,factor,norm_ne_zero_iff.mpr (coord_ne s x)]

theorem track_terminal (x : band s) : track s (1,x) = sectionMid s (orient s x) := by
  apply Subtype.ext
  refine congrArg s.chart (Prod.ext rfl (Subtype.ext ?_))
  change radius s (1,x) • (orient s x).val.2.val = (7/8:ℝ) • _
  simp [radius]

theorem track_fixed (t : I) (x : Boundary) : track s (t,sectionMid s x) = sectionMid s x := by
  have he : coords s (sectionMid s x) = middle x :=
    s.emb.injective (chart_unpack s _ _)
  have hr : radius s (t,sectionMid s x) = 7/8 := by
    simp only [radius,he,norm_middle]
    ring
  apply Subtype.ext
  refine congrArg s.chart (Prod.ext ?_ (Subtype.ext ?_))
  · change (orient s (sectionMid s x)).val.1 = x.val.1
    rw [orient_mid]
  · change radius s (t,sectionMid s x) • (orient s (sectionMid s x)).val.2.val = (7/8:ℝ) • _
    rw [hr,orient_mid]

def bandDeformation : ContinuousMap.HomotopyRel (ContinuousMap.id ↥(band s))
    ((sectionMid s).comp (orient s)) (range (sectionMid s)) where
  toContinuousMap := track s
  map_zero_left := track_initial s
  map_one_left := track_terminal s
  prop' t := by
    rintro _ ⟨x,rfl⟩
    exact track_fixed s t x

def bandEquiv : ContinuousMap.HomotopyEquiv (band s) Boundary where
  toFun := orient s
  invFun := sectionMid s
  left_inv := ⟨(bandDeformation s).toHomotopy.symm⟩
  right_inv := by
    have h : (orient s).comp (sectionMid s) = ContinuousMap.id Boundary :=
      ContinuousMap.ext (orient_mid s)
    rw [h]

end
end WildKnot.TubeLift.Collar
