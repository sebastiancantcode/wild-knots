import Quadrisecants.Window
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace Quadrisecants.Family

open Set

def Rect.box (R : Rect) (η : ℝ) : Set (Base × ℝ) := R.base ×ˢ Icc (-η) η

private theorem Rect.side (R : Rect) {η z : ℝ} {x : Base} (hx : x ∈ frontier R.base)
    (hz : z ∈ Icc (-η) η) : (x,z) ∈ frontier (R.box η) := by
  rw [Rect.box, frontier, interior_prod_eq]
  exact ⟨subset_closure ⟨R.compact.isClosed.frontier_subset hx, hz⟩, fun h => hx.2 h.1⟩

theorem Rect.equator (R : Rect) {η : ℝ} (he : 0 < η) {x : Base}
    (hx : x ∈ frontier R.base) : (x,(0 : ℝ)) ∈ frontier (R.box η) :=
  R.side hx ⟨neg_nonpos.mpr he.le, he.le⟩

private theorem Rect.cap (R : Rect) {η k : ℝ} (he : 0 < η) (hk : k = η ∨ k = -η)
    {x : Base} (hx : x ∈ R.base) : (x,k) ∈ frontier (R.box η) := by
  rw [Rect.box, frontier, interior_prod_eq, interior_Icc]
  have hle : -η ≤ η := (neg_nonpos.mpr he.le).trans he.le
  rcases hk with rfl | rfl
  · exact ⟨subset_closure ⟨hx, right_mem_Icc.mpr hle⟩, fun h => lt_irrefl _ h.2.2⟩
  · exact ⟨subset_closure ⟨hx, left_mem_Icc.mpr hle⟩, fun h => lt_irrefl _ h.2.1⟩

/-- A nonvanishing phase on one closed half of the box boundary admits a
single continuous real argument on the equator. -/
theorem cap_phase {R : Rect} {η : ℝ} (he : 0 < η) (k : ℝ) (hk : k = η ∨ k = -η)
    (f : ↥(frontier (R.box η)) → ℂ) (hf : Continuous f)
    (hn : ∀ w, 0 ≤ w.val.2 * k → f w ≠ 0) :
    ∃ a : Base → ℝ, ContinuousOn a (frontier R.base) ∧
      ∀ (x : Base) (hx : x ∈ frontier R.base), Complex.exp (a x * Complex.I) =
        NormedSpace.normalize (f ⟨(x,0), R.equator he hx⟩) := by
  classical
  let D := frontier R.base
  let p : Base := (R.l,0)
  have hp : p ∈ R.base := ⟨left_mem_Icc.mpr R.lr.le, neg_nonpos.mpr R.ht.le, R.ht.le⟩
  let w : frontier (R.box η) := ⟨(p,k), R.cap he hk hp⟩
  -- Move across the cap, then along its vertical sides.
  let r := fun u : unitInterval => min (2 * (u : ℝ)) 1
  let s := fun u : unitInterval => min (2 * (1 - (u : ℝ))) 1
  have hs (u) : s u ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (mul_nonneg (by norm_num) (sub_nonneg.mpr u.property.2)) zero_le_one, min_le_right _ _⟩
  let H := fun v : unitInterval × D =>
    ((1 - r v.1) • p + r v.1 • v.2.val, s v.1 * k)
  have ch : Continuous H := by unfold H r s; fun_prop
  have mh (v) : H v ∈ frontier (R.box η) := by
    have hr : r v.1 ∈ Icc (0 : ℝ) 1 :=
      ⟨le_min (mul_nonneg (by norm_num) v.1.property.1) zero_le_one, min_le_right _ _⟩
    have hcv : Convex ℝ R.base := (convex_Icc _ _).prod (convex_Icc _ _)
    unfold H
    rcases le_total (2 * (v.1 : ℝ)) 1 with h | h
    · have es : s v.1 = 1 := min_eq_right (by linarith)
      rw [es, one_mul]
      exact R.cap he hk (hcv hp (R.compact.isClosed.frontier_subset v.2.property)
        (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _))
    · have er : r v.1 = 1 := min_eq_right h
      rw [er, sub_self, zero_smul, one_smul, zero_add]
      apply R.side v.2.property
      have hlo := mul_nonneg (hs v.1).1 he.le
      have hhi := mul_le_of_le_one_left he.le (hs v.1).2
      rcases hk with h | h <;> rw [h] <;> constructor <;> linarith
  let L := fun v => f ⟨H v, mh v⟩
  have cl : Continuous L := hf.comp (ch.subtype_mk mh)
  have nl (v) : L v ≠ 0 := by
    apply hn
    change 0 ≤ s v.1 * k * k
    rw [mul_assoc]
    exact mul_nonneg (hs v.1).1 (mul_self_nonneg k)
  have cn : Continuous (fun v => NormedSpace.normalize (L v)) :=
    (cl.norm.inv₀ fun v => norm_ne_zero_iff.mpr (nl v)).smul cl
  let P : C(unitInterval × D, Circle) := ⟨fun v => ⟨NormedSpace.normalize (L v),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (nl v))⟩, cn.subtype_mk _⟩
  let c : Circle := ⟨NormedSpace.normalize (f w), mem_sphere_zero_iff_norm.mpr
    (NormedSpace.norm_normalize (hn w (mul_self_nonneg k)))⟩
  obtain ⟨θ,hθ⟩ := Circle.exp_surjective c
  let a₀ : C(D, ℝ) := .const D θ
  have h₀ (x : D) : P (0,x) = Circle.exp (a₀ x) := by
    change P (0,x) = Circle.exp θ
    rw [hθ]
    apply Subtype.ext
    exact congrArg (NormedSpace.normalize ∘ f)
      (show (⟨H (0,x), mh _⟩ : frontier (R.box η)) = w by
        apply Subtype.ext
        norm_num [H, r, s, w])
  let A := Circle.isCoveringMap_exp.liftHomotopy P a₀ h₀
  let a := fun x => if hx : x ∈ D then A (1,⟨x,hx⟩) else 0
  refine ⟨a, continuousOn_iff_continuous_domRestrict.mpr ?_, ?_⟩
  · have eq : D.domRestrict a = fun x => A (1,x) := by
      funext x
      simp [domRestrict, a, x.property]
    rw [show frontier R.base = D from rfl, eq]
    exact A.continuous.comp (continuous_const.prodMk continuous_id)
  · intro x hx
    let y : D := ⟨x,hx⟩
    have ea : a x = A (1,y) := dite_eq_left hx
    rw [ea]
    have hl : Complex.exp (A (1,y) * Complex.I) = NormedSpace.normalize (L (1,y)) :=
      congrArg (fun z : Circle => (z : ℂ))
        (congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts P a₀ h₀) (1,y))
    refine hl.trans (congrArg (NormedSpace.normalize ∘ f) ?_)
    apply Subtype.ext
    norm_num [H, r, s, y]

end Quadrisecants.Family
