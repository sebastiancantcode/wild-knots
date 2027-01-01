import Quadrisecants.BoxBoundaryCollar
import Quadrisecants.BoxBoundary

/-! An exterior open set meeting the open box along the radial collar. -/
namespace Quadrisecants.Family
open Set Metric
noncomputable section

namespace BoxBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B K : Set E} (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
  (cl : IsClosed K) (ne : K.Nonempty)

def depth (B K : Set E) (x : E) : ℝ :=
  (1 - gauge B x) / width K (project B x)

include op cv h0 cl ne in
theorem depth_data {x : E} (hx : x ∈ (B \ K) ∩ outer B K) :
    project B x ∈ frontier B \ K ∧ depth B K x ∈ Ioo (0:ℝ) 1 ∧
    inward K (project B x) (depth B K x) = x := by
  have a := gauge_lt_one_of_mem_of_isOpen op hx.1.1
  have b : 1 < gauge B x + width K (project B x) := hx.2.2
  have c : 0 < gauge B x := hx.2.1
  have wp : 0 < width K (project B x) := by linarith
  refine ⟨⟨(gauge_eq_one_iff_mem_frontier cv (op.mem_nhds h0)).mp (gauge_project c),
    (width_pos cl ne).mp wp⟩, ⟨div_pos (sub_pos.mpr a) wp, (div_lt_iff₀ wp).mpr ?_⟩,?_⟩
  · linarith
  · rw [inward,depth,div_mul_cancel₀ _ wp.ne',sub_sub_cancel,project,smul_inv_smul₀ c.ne']

def collar (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
    (cl : IsClosed K) (ne : K.Nonempty) :
    ↥((B \ K) ∩ outer B K) ≃ₜ (↥(frontier B \ K) × ↥(Ioo (0:ℝ) 1)) where
  toFun x := (⟨project B x,(depth_data op cv h0 cl ne x.property).1⟩,
    ⟨depth B K x,(depth_data op cv h0 cl ne x.property).2.1⟩)
  invFun pt := ⟨inward K pt.1 pt.2,(inward_data op cv h0 cl ne pt.1.property pt.2.property).1⟩
  left_inv x := Subtype.ext (depth_data op cv h0 cl ne x.property).2.2
  right_inv pt := by
    obtain ⟨_,eq,hp⟩ := inward_data op cv h0 cl ne pt.1.property pt.2.property
    refine Prod.ext (Subtype.ext hp) (Subtype.ext ?_)
    change depth B K (inward K pt.1.val pt.2.val) = pt.2.val
    rw [depth,hp,eq,sub_sub_cancel,mul_div_cancel_right₀ _ ((width_pos cl ne).mpr pt.1.property.2).ne']
  continuous_toFun := by
    have cp : Continuous (fun x : ↥((B \ K) ∩ outer B K) => project B x) :=
      ((continuous_project op cv h0).mono (show (B \ K) ∩ outer B K ⊆ _ from
        fun _ hx => hx.2.1)).domRestrict
    have cg := (continuous_gauge cv (op.mem_nhds h0)).comp
      (continuous_subtype_val (p := (· ∈ (B \ K) ∩ outer B K)))
    have cd : Continuous (fun x : ↥((B \ K) ∩ outer B K) => depth B K x) :=
      (continuous_const.sub cg).div ((continuous_width K).comp cp)
        (fun x => ((width_pos cl ne).mpr (depth_data op cv h0 cl ne x.property).1.2).ne')
    exact (cp.subtype_mk _).prodMk (cd.subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold inward
    exact (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).mul
      ((continuous_width K).comp (continuous_subtype_val.comp continuous_fst)))).smul
        (continuous_subtype_val.comp continuous_fst)

theorem overlap_connected {X : Type*} [TopologicalSpace X] {O Z : Set X}
    (e : ↥O ≃ₜ (↥Z × ↥(Ioo (0:ℝ) 1))) (pc : IsPathConnected Z) : IsPathConnected O := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp pc
  let _ := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Ioo (0:ℝ) 1).isPathConnected (nonempty_Ioo.mpr zero_lt_one))
  exact isPathConnected_iff_pathConnectedSpace.mpr e.symm.pathConnectedSpace

end BoxBoundary

open BoxBoundary

theorem ParamArc.exterior_cover {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K B : Set E} (A : ParamArc K)
    (hd : Module.finrank ℝ E = 3) (op : IsOpen B) (cv : Convex ℝ B)
    (h0 : (0:E) ∈ B) (co : IsCompact (closure B)) :
    ∃ V : Set E, IsOpen V ∧ Kᶜ ⊆ (B \ K) ∪ V ∧ IsPathConnected ((B \ K) ∩ V) ∧
      Nonempty (↥((B \ K) ∩ V) ≃ₜ (↥(frontier B \ K) × ↥(Ioo (0:ℝ) 1))) ∧
      ∀ T : Set E, IsOpen T → B \ K ⊆ T → T ⊆ Kᶜ → IsPathConnected T →
        IsPathConnected (T ∩ V) := by
  have ne : K.Nonempty := by
    rw [← A.image]
    exact ⟨A.k A.p,mem_image_of_mem A.k A.base⟩
  have cov := cover_outer op cv h0 A.closed ne
  have ov := open_outer op cv h0 K
  let e := collar op cv h0 A.closed ne
  have pc := A.frontier_connected hd op cv ⟨0,h0⟩ co
  have meet := overlap_connected e pc
  exact ⟨outer B K,ov,cov,meet,⟨e⟩,fun _ ot sub off ct =>
    outside_connected (op.sdiff A.closed) ov ot sub (off.trans cov) ct meet⟩

end
end Quadrisecants.Family
