import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Making a pair of moving points antipodal

Use the midpoint of the chord as the center of radial projection. Strict
convexity puts the midpoint inside the ball. Every ray from there hits
the sphere exactly once. Normalizing its displacement from the midpoint
sends each endpoint of the chord to the negative of the other.
-/

noncomputable section
namespace Quadrisecants.Midpoint

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b x y : E}

def center (a b : E) : E := (1 / 2 : ℝ) • (a + b)

def F (a b x : E) : E := ‖x - center a b‖⁻¹ • (x - center a b)

def valid (E : Type*) [NormedAddCommGroup E] : Set (E × E × E) :=
  {p | p.1 ∈ sphere (0 : E) 1 ∧ p.2.1 ∈ sphere (0 : E) 1 ∧
    p.1 ≠ p.2.1 ∧ p.2.2 ∈ sphere (0 : E) 1}

theorem center_lt (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1)
    (hab : a ≠ b) : ‖center a b‖ < 1 := by
  rw [mem_sphere_zero_iff_norm] at ha hb
  exact ((norm_midpoint_lt_iff (ha.trans hb.symm)).mpr hab).trans_eq ha

theorem radius_pos (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1)
    (hab : a ≠ b) (hx : x ∈ sphere (0 : E) 1) : 0 < ‖x - center a b‖ := by
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  intro he
  apply (center_lt ha hb hab).ne
  rw [← he]
  exact mem_sphere_zero_iff_norm.mp hx

theorem continuousOn_F :
    ContinuousOn (fun p : E × E × E => F p.1 p.2.1 p.2.2) (valid E) := by
  have hd : ContinuousOn (fun p : E × E × E => p.2.2 - center p.1 p.2.1) (valid E) :=
    (continuous_snd.snd.sub (continuous_const.smul (continuous_fst.add continuous_snd.fst))).continuousOn
  exact (hd.norm.inv₀ (fun _ h => (radius_pos h.1 h.2.1 h.2.2.1 h.2.2.2).ne')).smul hd

theorem F_opposite (a b : E) : F a b b = -F a b a := by
  have he : b - center a b = -(a - center a b) := by unfold center; module
  rw [F, F, he, norm_neg, smul_neg]

theorem mapsTo_F (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1)
    (hab : a ≠ b) : MapsTo (F a b) (sphere (0 : E) 1) (sphere (0 : E) 1) := by
  intro x hx
  have h := radius_pos ha hb hab hx
  rw [mem_sphere_zero_iff_norm, F, norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le,
    inv_mul_cancel₀ h.ne']

theorem radial (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1)
    (hab : a ≠ b) (hx : x ∈ sphere (0 : E) 1) :
    ‖x - center a b‖ • F a b x = x - center a b := by
  rw [F, smul_smul, mul_inv_cancel₀ (radius_pos ha hb hab hx).ne', one_smul]

/-- If two points on the same ray have different radii, the nearer one
lies strictly inside the ball. -/
private lemma radius_le (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1)
    (hab : a ≠ b) (hx : x ∈ sphere (0 : E) 1) (hy : y ∈ sphere (0 : E) 1)
    (he : F a b x = F a b y) : ‖y - center a b‖ ≤ ‖x - center a b‖ := by
  by_contra! h
  let t := ‖x - center a b‖ / ‖y - center a b‖
  have py := radius_pos ha hb hab hy
  have ht : 0 < t := div_pos (radius_pos ha hb hab hx) py
  have hl : t < 1 := (div_lt_one py).mpr h
  have he' : t • (y - center a b) = x - center a b := by
    rw [← radial ha hb hab hy, smul_smul, show t * ‖y - center a b‖ = ‖x - center a b‖
      from div_mul_cancel₀ _ py.ne', ← he, radial ha hb hab hx]
  have hx' : x = (1 - t) • center a b + t • y := by
    calc
      _ = (x - center a b) + center a b := (sub_add_cancel _ _).symm
      _ = _ := by rw [← he']; module
  have ha' := norm_add_le ((1 - t) • center a b) (t • y)
  rw [← hx', norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hl.le),
    Real.norm_of_nonneg ht.le, mem_sphere_zero_iff_norm.mp hx, mem_sphere_zero_iff_norm.mp hy] at ha'
  linarith only [ha', mul_lt_mul_of_pos_left (center_lt ha hb hab) (sub_pos.mpr hl)]

theorem injOn_F (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1)
    (hab : a ≠ b) : InjOn (F a b) (sphere (0 : E) 1) := by
  intro x hx y hy he
  have hr := le_antisymm (radius_le ha hb hab hy hx he.symm) (radius_le ha hb hab hx hy he)
  have hx' := radial ha hb hab hx
  rw [hr, he, radial ha hb hab hy] at hx'
  exact (sub_left_inj.mp hx').symm

theorem surjOn_F (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1)
    (hab : a ≠ b) : SurjOn (F a b) (sphere (0 : E) 1) (sphere (0 : E) 1) := by
  intro u hu
  rw [mem_sphere_zero_iff_norm] at hu
  let r := fun t : ℝ => ‖t • u + center a b‖
  have h0 : r 0 < 1 := by simpa [r] using center_lt ha hb hab
  have h2 : 1 ≤ r 2 := by
    have h := norm_sub_le ((2 : ℝ) • u + center a b) (center a b)
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg zero_le_two, hu] at h
    unfold r
    linarith only [h, center_lt ha hb hab]
  have hr : Continuous r := ((continuous_id.smul continuous_const).add continuous_const).norm
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_two hr.continuousOn
    (show (1 : ℝ) ∈ Icc (r 0) (r 2) from ⟨h0.le,h2⟩)
  have hp : 0 < t := ht.1.lt_of_ne (fun e => h0.ne (e.symm ▸ ht'))
  refine ⟨t • u + center a b, mem_sphere_zero_iff_norm.mpr ht', ?_⟩
  rw [F, add_sub_cancel_right, norm_smul, hu, mul_one, Real.norm_of_nonneg hp.le,
    smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

theorem bijOn_F (ha : a ∈ sphere (0 : E) 1) (hb : b ∈ sphere (0 : E) 1)
    (hab : a ≠ b) : BijOn (F a b) (sphere (0 : E) 1) (sphere (0 : E) 1) :=
  ⟨mapsTo_F ha hb hab, injOn_F ha hb hab, surjOn_F ha hb hab⟩

end Quadrisecants.Midpoint
