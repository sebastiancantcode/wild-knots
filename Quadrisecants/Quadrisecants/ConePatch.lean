import Quadrisecants.Solid
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# A height separating the two caps

Fix the column length first. On the compact set of coincidences the
columns are radial. Strict inequalities for both ends then persist on
an open set where the winding argument supplies a smaller rectangle.
-/

namespace Quadrisecants.Family.Window
open Set Columns

variable {E : Type*} [NormedAddCommGroup E] {K L U : Set E}

section Normed
variable [NormedSpace ℝ E] (w : Window K)

/-- The affine coordinate agrees with signed radial distance on the core. -/
theorem point_core {i : Base} (hi : i ∈ w.C) (t : ℝ) :
    point (w.p.point i) (w.q.point i) t = t • direction (w.p.point i) := by
  have e : direction (w.p.point i) = direction (w.q.point i) := w.same hi
  have h := Secant.column_over_zero (w.order i hi) (direction (w.p.point i)) t
  rw [(direction_spec (w.p.pos i (w.sub hi))).2, e,
    (direction_spec (w.q.pos i (w.sub hi))).2, ← e] at h
  exact h

/-- A positive functional on all the core directions separates the
caps of a patch of nonzero winding in any prescribed open target. -/
theorem patch_positive (z : E →L[ℝ] ℝ)
    (hz : ∀ i ∈ w.C, 0 < z (direction (w.p.point i)))
    (hL : IsClosed L) (h0 : 0 ∈ L) (hk : Local.marked K = ∅)
    (hU : IsOpen U) (hu : 0 ∈ U) (hloc : U ∩ L ⊆ K) :
    ∃ P : Patch w L U, ∀ i : P.R.base,
      z (P.mapPoint (i.val,-P.η)) < 0 ∧ 0 < z (P.mapPoint (i.val,P.η)) := by
  obtain ⟨V,η,hV,hCV,vd,hη,ord,ins,clr⟩ := tube_columns
    w.compact w.domain w.sub w.same hL h0 hk hU hu hloc w.p.cp w.q.cp w.p.mem w.q.mem
    (fun i hi => w.q.pos i (w.sub hi)) w.order
  let a (t : ℝ) (i : Base) := z (point (w.p.point i) (w.q.point i) t)
  have ct (t : ℝ) : ContinuousOn (a t) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    have cp := w.p.cp.comp_continuous (f := (Subtype.val : V → Base))
      continuous_subtype_val (fun i => vd i.property)
    have cq := w.q.cp.comp_continuous (f := (Subtype.val : V → Base))
      continuous_subtype_val (fun i => vd i.property)
    exact z.continuous.comp (Secant.column_continuous cp.norm cq.norm
      (continuous_const (y := t)) cp cq (fun i => (ord i i.property).2))
  let W := V ∩ (fun i => (a (-η) i, a η i)) ⁻¹' (Iio 0 ×ˢ Ioi 0)
  have ow : IsOpen W := ((ct (-η)).prodMk (ct η)).isOpen_inter_preimage hV
    (isOpen_Iio.prod isOpen_Ioi)
  have cw : w.C ⊆ W := by
    intro i hi
    refine ⟨hCV hi,?_,?_⟩
    · change a (-η) i < 0
      unfold a
      rw [w.point_core hi, map_smul, smul_eq_mul]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη.1) (hz i hi)
    · change 0 < a η i
      unfold a
      rw [w.point_core hi, map_smul, smul_eq_mul]
      exact mul_pos hη.1 (hz i hi)
  obtain ⟨R,core,hR,ind⟩ := w.locate W ow cw
  have rv : R.base ⊆ V := fun _ hi => (hR hi).1.1
  have rd : R.base ⊆ w.D := rv.trans vd
  let _ : CompactSpace R.base := isCompact_iff_compactSpace.mp R.compact
  have graph := (graph_on_base (p := fun i : R.base => w.p.point i)
    (q := fun i : R.base => w.q.point i) hL hk hloc
    (w.p.cp.comp_continuous continuous_subtype_val (fun i => rd i.property))
    (w.q.cp.comp_continuous continuous_subtype_val (fun i => rd i.property))
    (fun i => w.p.mem i (rd i.property)) (fun i => w.q.mem i (rd i.property))
    (fun i => (ord i (rv i.property)).2) hη.1 (fun i => (ord i (rv i.property)).1)
    (fun i => ins i (rv i.property))).1
  exact ⟨⟨R,η,hη,core,rd,ind,fun i hi => ord i (rv hi),
    fun i hi => ins i (rv hi),fun i hi => clr i (rv hi),graph⟩,
    fun i => (hR i.property).1.2⟩

end Normed

variable [InnerProductSpace ℝ E] (w : Window K)

/-- With a singleton core one can take height in its unique direction. -/
theorem patch_caps (hc : w.C.Subsingleton)
    (hL : IsClosed L) (h0 : 0 ∈ L) (hk : Local.marked K = ∅)
    (hU : IsOpen U) (hu : 0 ∈ U) (hloc : U ∩ L ⊆ K) :
    ∃ P : Patch w L U, ∃ z : E →L[ℝ] ℝ, ∀ i : P.R.base,
      z (P.mapPoint (i.val,-P.η)) < 0 ∧ 0 < z (P.mapPoint (i.val,P.η)) := by
  obtain ⟨j,hj⟩ := w.nonempty
  let z := innerSL ℝ (direction (w.p.point j))
  have hz (i) (hi : i ∈ w.C) : 0 < z (direction (w.p.point i)) := by
    rw [hc hi hj]
    unfold z
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq,
      (direction_spec (w.p.pos j (w.sub hj))).1, one_pow]
    exact zero_lt_one
  obtain ⟨P,hP⟩ := w.patch_positive z hz hL h0 hk hU hu hloc
  exact ⟨P,z,hP⟩

end Quadrisecants.Family.Window
