import Quadrisecants.ConeContact
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Plane contacts of an arc with no flat interior point

Look at a planar piece from a point off its plane. The common nonzero
height of the translated points makes their directions distinct.
Thus the radial graph argument applies without a bound on collinear hits.
-/

namespace Quadrisecants
open Set Filter Columns Wild Metric
open scoped Topology
noncomputable section

namespace ConeContact
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

/-- From a viewpoint off a plane, an embedded planar arc is a radial graph. -/
theorem flat_of_plane {B : ℝ} {γ : ℝ → E} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (z : E →ₗ[ℝ] ℝ) (r : ℝ) (off : ∃ w : E, z w ≠ r)
    (h : ∀ t ∈ Icc (-B) B, z (γ t) = r) :
    FlatAt (γ '' Icc (-B) B) (γ 0) := by
  obtain ⟨w,hw⟩ := off
  let e := (Homeomorph.subRight w).toOpenPartialHomeomorph
  refine Rays.pull_flat e (fun _ _ => trivial) (show γ 0 ∈ e.source from trivial) ?_
  rw [image_image]
  let f := fun t => γ t - w
  have val (t) (ht : t ∈ Icc (-B) B) : z (f t) = r - z w := by
    rw [show f t = γ t - w from rfl, map_sub, h _ ht]
  have nz : r - z w ≠ 0 := sub_ne_zero.mpr hw.symm
  have pos (t) (ht : t ∈ Icc (-B) B) : 0 < ‖f t‖ := by
    apply norm_pos_iff.mpr
    intro eq
    exact nz ((val t ht).symm.trans (by rw [eq, map_zero]))
  have inj : InjOn f (Icc (-B) B) := fun _ ha _ hb eq => hi ha hb (sub_left_inj.mp eq)
  refine flat_of_direction (γ := f) hB (hc.sub continuousOn_const) inj pos ?_
  intro x hx y hy eq
  have u : ‖f x‖⁻¹ * (r - z w) = ‖f y‖⁻¹ * (r - z w) := by
    rw [← val x hx, ← smul_eq_mul, ← map_smul, ← smul_eq_mul,
      show ‖f x‖⁻¹ • f x = ‖f y‖⁻¹ • f y from eq, map_smul, val x hx, val y hy]
  have m : ‖f x‖ = ‖f y‖ := inv_injective (mul_right_cancel₀ nz u)
  have v := (direction_spec (pos x hx)).2
  rw [show direction (f x) = direction (f y) from eq, m, (direction_spec (pos y hy)).2] at v
  exact inj hx hy v.symm

end ConeContact

namespace Family.ParamArc
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {K : Set E} (A : ParamArc K)

/-- An entire parameter interval in a proper affine plane would have a flat midpoint. -/
theorem no_plane_interval (hw : ∀ t ∈ Ioo A.a A.b, ¬ FlatAt K (A.k t))
    (z : E →ₗ[ℝ] ℝ) (r : ℝ) (off : ∃ w : E, z w ≠ r)
    {a b : ℝ} (hab : a < b) (sub : Icc a b ⊆ Icc A.a A.b) :
    ¬ ∀ t ∈ Icc a b, z (A.k t) = r := by
  intro h
  let c := (a+b)/2
  let d := (b-a)/2
  have hd : 0 < d := half_pos (sub_pos.mpr hab)
  have hc : c ∈ Ioo a b := ⟨by unfold c; linarith, by unfold c; linarith⟩
  have he : c ∈ Ioo A.a A.b :=
    ⟨(sub (left_mem_Icc.mpr hab.le)).1.trans_lt hc.1,
      hc.2.trans_le (sub (right_mem_Icc.mpr hab.le)).2⟩
  let v : ℝ → ℝ := fun t => c + t
  have vm : MapsTo v (Icc (-d) d) (Icc a b) := by
    intro t ht
    change a ≤ c + t ∧ c + t ≤ b
    dsimp [d] at ht
    dsimp [c]
    constructor <;> linarith [ht.1,ht.2]
  have vi : InjOn v (Icc (-d) d) := fun _ _ _ _ e => add_left_cancel e
  have vf : (A.k ∘ v) '' Icc (-d) d = A.k '' Icc a b := by
    rw [image_comp]
    apply congrArg (A.k '' ·)
    refine Subset.antisymm vm.image_subset ?_
    intro x hx
    refine ⟨x-c,?_,add_sub_cancel _ _⟩
    dsimp [c,d]
    constructor <;> linarith [hx.1,hx.2]
  have flat := ConeContact.flat_of_plane (γ := A.k ∘ v) hd
    ((A.cont.mono sub).comp (continuous_const.add continuous_id).continuousOn vm)
    ((A.inj.mono sub).comp vi vm) z r off (fun _ hx => h _ (vm hx))
  rw [vf, Function.comp_apply, show v 0 = c from add_zero c] at flat
  exact hw c he ((flatAt_congr (A.subarc_germ sub hc)).mp flat)

/-- This includes finite families of box faces and permits accumulating contacts. -/
theorem totallyDisconnected_planes (hw : ∀ t ∈ Ioo A.a A.b, ¬ FlatAt K (A.k t))
    {ι : Type*} [Countable ι] (z : ι → E →ₗ[ℝ] ℝ) (r : ι → ℝ)
    (off : ∀ i, ∃ w : E, z i w ≠ r i) :
    IsTotallyDisconnected {t ∈ Icc A.a A.b | ∃ i, z i (A.k t) = r i} := by
  let T (i : ι) := {t ∈ Icc A.a A.b | z i (A.k t) = r i}
  have cl (i : ι) : IsClosed (T i) :=
    isClosed_Icc.isClosed_eq ((z i).continuous_of_finiteDimensional.comp_continuousOn A.cont)
      continuousOn_const
  have nd (i : ι) : IsNowhereDense (T i) := by
    change interior (closure (T i)) = ∅
    rw [(cl i).closure_eq]
    refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨δ,hδ,sub⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have seg : Icc x (x+δ) ⊆ T i := by
      intro t ht
      apply sub
      rw [mem_closedBall,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)]
      linarith [ht.2]
    exact A.no_plane_interval hw (z i) (r i) (off i) (lt_add_of_pos_right x hδ)
      (fun _ ht => (seg ht).1) (fun _ ht => (seg ht).2)
  have empty := interior_iUnion_of_isClosed cl nd
  refine isTotallyDisconnected_iff_lt.mpr fun x _ y _ hxy => ?_
  by_contra! h
  have sub : Ioo x y ⊆ ⋃ i, T i := by
    intro t ht
    have e : t ∈ {t ∈ Icc A.a A.b | ∃ i, z i (A.k t) = r i} :=
      by_contra fun hn => h t hn ht
    obtain ⟨i,hi⟩ := e.2
    exact mem_iUnion.mpr ⟨i,e.1,hi⟩
  have incl := interior_maximal sub isOpen_Ioo
  rw [empty] at incl
  exact (nonempty_Ioo.mpr hxy).not_subset_empty incl

end Family.ParamArc
end
end Quadrisecants
