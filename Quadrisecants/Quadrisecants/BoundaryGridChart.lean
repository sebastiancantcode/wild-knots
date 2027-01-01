import Quadrisecants.BoundaryGrid
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! A path-complementary domain admits a plane chart. A compact part of
this chart fits in a smaller closed disk with another collar to spare. -/
namespace Quadrisecants.BoundaryGrid
open Set Metric
noncomputable section

variable {S : Type*} [TopologicalSpace S] {U P C : Set S}

theorem plane (h : Face.DiskTheorem S) (hp : Face.PathDomain P U) :
    IsOpen U ∧ Nonempty (ℂ ≃ₜ U) := by
  obtain ⟨f,c,i,o,e⟩ := h P U hp
  let B := ball (0 : ℂ) 1
  have co := (c.mono (show B ⊆ closedBall 0 1 from ball_subset_closedBall)).domRestrict
  have io : Function.Injective (B.domRestrict f) := fun x y e =>
    Subtype.ext (i x.property y.property e)
  have oo : IsOpenMap (B.domRestrict f) := by
    intro V hv
    change IsOpen ((f ∘ (Subtype.val : ↥B → ℂ)) '' V)
    rw [image_comp]
    exact o _ (fun _ ⟨x,_,eq⟩ => eq ▸ x.property)
      (isOpen_ball.isOpenMap_subtype_val _ hv)
  have embed := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap co io oo
  have he : range (B.domRestrict f) = U := (range_domRestrict f B).trans e
  exact ⟨e ▸ o _ Subset.rfl isOpen_ball,
    ⟨Homeomorph.unitBall.trans (embed.toIsEmbedding.toHomeomorph.trans
      (.setCongr he))⟩⟩

theorem Disk.capture (e : ℂ ≃ₜ U) (op : IsOpen U) (hc : IsCompact C) (sub : C ⊆ U) :
    ∃ D : Disk S, C ⊆ D.inner ∧ D.outer ⊆ U := by
  let f : ℂ → S := Subtype.val ∘ e
  have cf : Continuous f := continuous_subtype_val.comp e.continuous
  have jf : Function.Injective f := Subtype.val_injective.comp e.injective
  have of' : IsOpenMap f := op.isOpenMap_subtype_val.comp e.isOpenMap
  have cov : C ⊆ ⋃ r : ℝ, f '' ball 0 r := by
    intro x hx
    obtain ⟨z,hz⟩ := e.surjective ⟨x,sub hx⟩
    exact mem_iUnion.mpr ⟨dist z 0 + 1,z,mem_ball.mpr (lt_add_one _),congrArg Subtype.val hz⟩
  obtain ⟨r,hr⟩ := hc.elim_directed_cover (fun r : ℝ => f '' ball 0 r)
    (fun _ => of' _ isOpen_ball) cov (fun i j => ⟨max i j,
      image_mono (ball_subset_ball (le_max_left _ _)),
      image_mono (ball_subset_ball (le_max_right _ _))⟩)
  let R := max 1 r
  have pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have pos' : 0 < 2 * R := by positivity
  let g (x : ℂ) := f ((2 * R) • x)
  have cg : Continuous g := cf.comp (show Continuous (fun x : ℂ => (2 * R) • x) by fun_prop)
  have jg : Function.Injective g := jf.comp (smul_right_injective ℂ pos'.ne')
  have og : IsOpenMap g := of'.comp (isOpenMap_smul₀ pos'.ne')
  let D : Disk S := ⟨g,cg.continuousOn,jg.injOn,fun W _ => og W,1/2,by norm_num,by norm_num⟩
  refine ⟨D,?_,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := hr hx
    have he : ‖z‖ < R := lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (le_max_right _ _)
    refine ⟨(2 * R)⁻¹ • z,mem_ball_zero_iff.mpr ?_,
      congrArg f (smul_inv_smul₀ pos'.ne' z)⟩
    change ‖(2 * R)⁻¹ • z‖ < 1 / 2
    rw [norm_smul,norm_inv,Real.norm_of_nonneg pos'.le,inv_mul_lt_iff₀ pos']
    linarith
  · rintro _ ⟨x,_,rfl⟩
    exact (e ((2 * R) • x)).property

end
end Quadrisecants.BoundaryGrid
