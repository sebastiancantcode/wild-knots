import Quadrisecants.FacePathJoin
import Quadrisecants.FirstExit
import Quadrisecants.MissingPoint
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
The intersection of an embedded arc with a round sphere is again an
injective image of compact real parameters. Hence it leaves a nonempty
path connected complement on that sphere.
-/
namespace Quadrisecants.Family
open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem sphere_param (m : E) {r : ℝ} (hr : 0 < r) :
    ∃ f : sphere (0 : E) 1 → E, Continuous f ∧ Function.Injective f ∧
      range f = sphere m r := by
  let f (v : sphere (0 : E) 1) : E := m + r • v.val
  refine ⟨f, continuous_const.add (continuous_const.smul continuous_subtype_val), ?_, ?_⟩
  · intro v w e
    exact Subtype.ext (smul_right_injective E hr.ne' (add_left_cancel e))
  ext x
  constructor
  · rintro ⟨v,rfl⟩
    have hv := mem_sphere_zero_iff_norm.mp v.property
    rw [mem_sphere, dist_eq_norm, show f v - m = r • v.val by simp [f],
      norm_smul, hv, mul_one, Real.norm_of_nonneg hr.le]
  · intro hx
    have h : ‖r⁻¹ • (x - m)‖ = 1 := by
      rw [norm_smul, ← dist_eq_norm, mem_sphere.mp hx, norm_inv,
        Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
    refine ⟨⟨_, mem_sphere_zero_iff_norm.mpr h⟩, ?_⟩
    change m + r • (r⁻¹ • (x - m)) = x
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]

variable {T : Set ℝ} {k : ℝ → E} (hd : Module.finrank ℝ E = 3)
  (hT : IsCompact T) (hc : ContinuousOn k T) (hi : InjOn k T)

include hd hT hc hi in
theorem sphere_missing (m : E) {r : ℝ} (hr : 0 < r) :
    (sphere m r \ k '' T).Nonempty := by
  obtain ⟨f, cf, if', hf⟩ := sphere_param m hr
  let _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [hd]; norm_num)
  obtain ⟨v,hv⟩ := NormedSpace.sphere_nonempty (x := (0 : E)) |>.mpr zero_le_one
  obtain ⟨e⟩ := Face.sphere_puncture hd ⟨v,hv⟩
  let g := f ∘ Subtype.val ∘ e.symm
  have cg : Continuous g := cf.comp (continuous_subtype_val.comp e.symm.continuous)
  have ig : Function.Injective g := if'.comp (Subtype.val_injective.comp e.symm.injective)
  obtain ⟨z,_,hz⟩ := Separator.missing_point k hT hc (hT.image_of_continuousOn hc)
    (Subset.refl _) (hi.mono inter_subset_left) g cg.continuousOn ig.injOn
  exact ⟨g z, hf ▸ (show g z ∈ range f from ⟨_,rfl⟩), hz⟩

include hd hT hc hi in
theorem sphere_avoid [FiniteDimensional ℝ E] (m : E) {r : ℝ} (hr : 0 < r) :
    IsPathConnected (sphere m r \ k '' T) := by
  classical
  obtain ⟨x, hx⟩ := sphere_missing hd hT hc hi m hr
  refine ⟨x,hx,?_⟩
  intro y hy
  obtain ⟨f, cf, if', hf⟩ := sphere_param m hr
  obtain ⟨v,rfl⟩ := (show x ∈ range f from hf.symm ▸ hx.1)
  obtain ⟨w,rfl⟩ := (show y ∈ range f from hf.symm ▸ hy.1)
  let _ : Nonempty (sphere (0 : E) 1) := ⟨v⟩
  let B := T ∩ k ⁻¹' range f
  have hB : IsCompact B := hT.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hT.isClosed (isCompact_range cf).isClosed)
    inter_subset_left
  let g := Function.invFun f ∘ k
  have hg (t : ℝ) (ht : t ∈ B) : f (g t) = k t := Function.invFun_eq ht.2
  have cg : ContinuousOn g B := (cf.isClosedEmbedding if').toIsEmbedding.continuousOn_iff.mpr
    ((hc.mono inter_subset_left).congr hg)
  have ig : InjOn g B := fun t ht u hu e =>
    hi ht.1 hu.1 ((hg t ht).symm.trans ((congrArg f e).trans (hg u hu)))
  have eq : g '' B = f ⁻¹' (k '' T) := by
    ext a
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht.1, (hg t ht).symm⟩
    · rintro ⟨t, ht, h⟩
      have hb : t ∈ B := ⟨ht,a,h.symm⟩
      exact ⟨t,hb,if' ((hg t hb).trans h)⟩
  have hj := Face.joined_compl (Face.sphere_puncture hd)
    (show IsCompact (f ⁻¹' (k '' T)) from eq ▸ hB.image_of_continuousOn cg)
    hB g cg ig eq (v := v) (w := w) hx.2 hy.2
  apply (hj.map cf.continuousOn).mono
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨hf ▸ mem_range_self a,ha⟩

end Quadrisecants.Family
