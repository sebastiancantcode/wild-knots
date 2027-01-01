import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Tactic.Linarith

/-!
# The sphere obtained by filling a loop on both sides

Use the product norm on ℂ × ℝ. The unit sphere is the boundary of the
solid cylinder, so projection to the first coordinate agrees with the
longitude throughout the open belt. The two disk fillings depend only
on this first coordinate and agree everywhere on the cylindrical side.
-/

namespace Quadrisecants.Belt

noncomputable section
open Set Metric

abbrev C := ↥(sphere (0 : ℂ) 1)
abbrev D := ↥(closedBall (0 : ℂ) 1)
abbrev S := ↥(sphere (0 : ℂ × ℝ) 1)

def upper : Set S := {x | -(1 / 2 : ℝ) < x.val.2}
def lower : Set S := {x | x.val.2 < (1 / 2 : ℝ)}

theorem open_upper : IsOpen upper := isOpen_lt continuous_const continuous_subtype_val.snd
theorem open_lower : IsOpen lower := isOpen_lt continuous_subtype_val.snd continuous_const

theorem cover : upper ∪ lower = univ := by
  apply eq_univ_of_forall
  intro x
  change -(1 / 2 : ℝ) < x.val.2 ∨ x.val.2 < 1 / 2
  exact or_iff_not_imp_left.mpr fun h => (le_of_not_gt h).trans_lt (by norm_num)

theorem norm_eq (x : S) : max ‖x.val.1‖ |x.val.2| = 1 := by
  simpa only [Prod.norm_def, Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp x.property

theorem side (x : S) (hx : x ∈ upper ∩ lower) : x.val.1 ∈ sphere (0 : ℂ) 1 := by
  have hl : -(1 / 2 : ℝ) < x.val.2 := hx.1
  have hr : x.val.2 < (1 / 2 : ℝ) := hx.2
  have h : |x.val.2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  apply mem_sphere_zero_iff_norm.mpr
  exact le_antisymm ((le_max_left _ _).trans_eq (norm_eq x))
    (le_of_not_gt fun e => (max_lt e h).ne (norm_eq x))

def equator (z : C) : S := ⟨(z.val, 0), by
  rw [mem_sphere_zero_iff_norm, Prod.norm_mk, mem_sphere_zero_iff_norm.mp z.property,
    norm_zero, max_eq_left zero_le_one]⟩

theorem continuous_equator : Continuous equator :=
  (continuous_subtype_val.prodMk continuous_const).subtype_mk _

theorem equator_mem (z : C) : equator z ∈ upper ∩ lower := by
  change -(1 / 2 : ℝ) < 0 ∧ (0 : ℝ) < 1 / 2
  norm_num

def includeEquator (z : C) : ↥(upper ∩ lower) := ⟨equator z, equator_mem z⟩

def longitude (x : ↥(upper ∩ lower)) : C := ⟨x.val.val.1, side x.val x.property⟩

theorem continuous_includeEquator : Continuous includeEquator := continuous_equator.subtype_mk _

theorem continuous_longitude : Continuous longitude :=
  continuous_subtype_val.subtype_val.fst.subtype_mk _

@[simp] theorem longitude_includeEquator (z : C) : longitude (includeEquator z) = z := rfl

def diskProj (x : S) : D := ⟨x.val.1, mem_closedBall_zero_iff.mpr
  ((le_max_left _ _).trans_eq (norm_eq x))⟩

theorem continuous_diskProj : Continuous diskProj :=
  continuous_subtype_val.fst.subtype_mk _

def rim (z : C) : D := ⟨z.val, sphere_subset_closedBall z.property⟩

private def cone : ContinuousMap (unitInterval × C) D where
  toFun p := ⟨(p.1 : ℝ) • p.2.val, by
    rw [mem_closedBall_zero_iff, norm_smul_of_nonneg p.1.property.1,
      mem_sphere_zero_iff_norm.mp p.2.property, mul_one]
    exact p.1.property.2⟩
  continuous_toFun := by fun_prop

private theorem cone_radius (p : unitInterval × C) : ‖(cone p).val‖ = p.1.val := by
  change ‖(p.1 : ℝ) • p.2.val‖ = p.1.val
  rw [norm_smul_of_nonneg p.1.property.1, mem_sphere_zero_iff_norm.mp p.2.property, mul_one]

private theorem quotient_cone : Topology.IsQuotientMap cone := by
  refine .of_surjective_continuous ?_ cone.continuous
  intro z
  by_cases h : z.val = 0
  · let u : C := ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
    exact ⟨(0, u), Subtype.ext ((zero_smul ℝ u.val).trans h.symm)⟩
  let r : unitInterval := ⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
  let u : C := ⟨NormedSpace.normalize z.val, mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize h)⟩
  exact ⟨(r, u), Subtype.ext (NormedSpace.norm_smul_normalize z.val)⟩

variable {Z : Type*} [TopologicalSpace Z]

/-- Fill a loop in a contractible target by descending the contraction
along the quotient that collapses the central circle of polar coordinates. -/
theorem fill (hZ : ContractibleSpace Z) (γ : C → Z) (hc : Continuous γ) :
    ∃ F : D → Z, Continuous F ∧ ∀ z : C, F (rim z) = γ z := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic Z
  let G : ContinuousMap (unitInterval × C) Z :=
    ⟨fun p => H.symm (p.1, γ p.2), H.symm.continuous.comp
      (continuous_fst.prodMk (hc.comp continuous_snd))⟩
  have fac : Function.FactorsThrough G cone := by
    rintro ⟨r, z⟩ ⟨s, w⟩ he
    have hrs : r = s := Subtype.ext
      ((cone_radius (r, z)).symm.trans (he ▸ cone_radius (s, w)))
    subst s
    by_cases hr : r = 0
    · subst r
      change H.symm (0, γ z) = H.symm (0, γ w)
      rw [H.symm.apply_zero, H.symm.apply_zero]
      rfl
    · have hzw : z = w := Subtype.ext ((smul_right_inj (unitInterval.coe_ne_zero.mpr hr)).mp
        (congrArg Subtype.val he))
      rw [hzw]
  let F := quotient_cone.lift G fac
  refine ⟨F, F.continuous, fun z => ?_⟩
  have e : cone (1, z) = rim z := Subtype.ext (one_smul ℝ z.val)
  rw [← e]
  have g : F (cone (1, z)) = G (1, z) :=
    DFunLike.congr_fun (quotient_cone.lift_comp G fac) (1, z)
  exact g.trans (H.symm.apply_one (γ z))

/-- Both thickened hemispheres map to their designated sets. Throughout
the belt the map is the given loop evaluated at the longitude. -/
theorem extend {A B : Set Z} (ha : ContractibleSpace A) (hb : ContractibleSpace B)
    (γ : C → Z) (hc : Continuous γ) (hγ : ∀ z, γ z ∈ A ∩ B) :
    ∃ F : S → Z, Continuous F ∧ MapsTo F upper A ∧ MapsTo F lower B ∧
      (∀ z, F (equator z) = γ z) ∧
      ∀ x ∈ upper ∩ lower, ∀ z : C, x.val.1 = z.val → F x = γ z := by
  obtain ⟨f, cf, ef⟩ := fill ha (fun z => ⟨γ z, (hγ z).1⟩) (hc.subtype_mk _)
  obtain ⟨g, cg, eg⟩ := fill hb (fun z => ⟨γ z, (hγ z).2⟩) (hc.subtype_mk _)
  let F (x : S) : Z :=
    if 0 ≤ x.val.2 then (f (diskProj x)).val else (g (diskProj x)).val
  have agree (x : S) (z : C) (e : x.val.1 = z.val) :
      (f (diskProj x)).val = γ z ∧ (g (diskProj x)).val = γ z := by
    rw [show diskProj x = rim z from Subtype.ext e, ef, eg]
    exact ⟨rfl, rfl⟩
  have val (x : S) (z : C) (e : x.val.1 = z.val) : F x = γ z :=
    if h : 0 ≤ x.val.2 then (ite_eq_left h).trans (agree x z e).1
    else (ite_eq_right h).trans (agree x z e).2
  refine ⟨F, ?_, ?_, ?_, fun z => val _ z rfl, fun x _ z e => val x z e⟩
  · apply (cf.comp continuous_diskProj).subtype_val.if_le
      (cg.comp continuous_diskProj).subtype_val continuous_const continuous_subtype_val.snd
    intro x he
    have hx : x ∈ upper ∩ lower := by
      change -(1 / 2 : ℝ) < x.val.2 ∧ x.val.2 < 1 / 2
      rw [← he]
      norm_num
    obtain ⟨hf, hg⟩ := agree x ⟨_, side _ hx⟩ rfl
    exact hf.trans hg.symm
  · intro x hx
    by_cases h : 0 ≤ x.val.2
    · rw [show F x = (f (diskProj x)).val from ite_eq_left h]
      exact (f _).property
    · have m : x ∈ lower := (lt_of_not_ge h).trans (by norm_num : (0 : ℝ) < 1 / 2)
      let z : C := ⟨_, side x ⟨hx, m⟩⟩
      rw [val x z rfl]
      exact (hγ z).1
  · intro x hx
    by_cases h : 0 ≤ x.val.2
    · have m : x ∈ upper := (show -(1 / 2 : ℝ) < 0 by norm_num).trans_le h
      let z : C := ⟨_, side x ⟨m, hx⟩⟩
      rw [val x z rfl]
      exact (hγ z).2
    · rw [show F x = (g (diskProj x)).val from ite_eq_right h]
      exact (g _).property

end
end Quadrisecants.Belt
