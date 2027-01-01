import Mathlib.Analysis.Convex.Gauge
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith

/-!
An inward collar of a convex box relative to a deleted closed set.
At each point of the frontier its width is chosen using the distance
to that set. A radial coordinate identifies the overlap with a product.
-/
namespace Quadrisecants.Family.BoxBoundary
open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def width (K : Set E) (p : E) : ℝ := min 1 (infDist p K / (1 + ‖p‖))

def project (B : Set E) (x : E) : E := (gauge B x)⁻¹ • x

def outer (B K : Set E) : Set E :=
  {x | 0 < gauge B x ∧ 1 < gauge B x + width K (project B x)}

def inward (K : Set E) (p : E) (t : ℝ) : E := (1 - t * width K p) • p

variable {B K : Set E} {x p : E} (op : IsOpen B) (cv : Convex ℝ B) (h0 : (0:E) ∈ B)
  (cl : IsClosed K) (ne : K.Nonempty)

omit [NormedSpace ℝ E] in
theorem continuous_width (K : Set E) : Continuous (width K) :=
  continuous_const.min ((continuous_infDist_pt K).div
    (continuous_const.add continuous_norm) (fun _ => by positivity))

omit [NormedSpace ℝ E] in
include cl ne in
theorem width_pos : 0 < width K p ↔ p ∉ K := by
  rw [width,lt_min_iff,and_iff_right zero_lt_one,div_pos_iff_of_pos_right (by positivity),
    cl.notMem_iff_infDist_pos ne]

include op cv h0 in
theorem continuous_project : ContinuousOn (project B) {x | 0 < gauge B x} :=
  ((continuous_gauge cv (op.mem_nhds h0)).continuousOn.inv₀
    (fun x hx => (show 0 < gauge B x from hx).ne')).smul continuousOn_id

include op cv h0 in
theorem open_outer (K : Set E) : IsOpen (outer B K) := by
  have c := continuous_gauge cv (op.mem_nhds h0)
  have d := c.continuousOn.add
    ((continuous_width K).comp_continuousOn (continuous_project op cv h0))
  exact d.isOpen_inter_preimage (isOpen_lt continuous_const c)
    (show IsOpen (Ioi (1:ℝ)) from isOpen_Ioi)

include op cv h0 cl ne in
theorem cover_outer : Kᶜ ⊆ (B \ K) ∪ outer B K := by
  intro x hx
  by_cases xb : x ∈ B
  · exact Or.inl ⟨xb,hx⟩
  have gx : 1 ≤ gauge B x := le_of_not_gt fun h =>
    xb (interior_subset ((gauge_lt_one_iff_mem_interior cv (op.mem_nhds h0)).mp h))
  refine Or.inr ⟨zero_lt_one.trans_le gx,?_⟩
  rcases gx.eq_or_lt with e | h
  · have eq : project B x = x := by simp [project,← e]
    rw [eq,← e]
    exact lt_add_of_pos_right _ ((width_pos cl ne).mpr hx)
  have hw : 0 ≤ width K (project B x) :=
    le_min zero_le_one (div_nonneg infDist_nonneg (by positivity))
  exact h.trans_le (le_add_of_nonneg_right hw)

theorem gauge_project (hx : 0 < gauge B x) : gauge B (project B x) = 1 := by
  rw [project,gauge_smul_of_nonneg (inv_nonneg.mpr hx.le),smul_eq_mul,inv_mul_cancel₀ hx.ne']

theorem inward_free {t : ℝ} (ht : 0 < t) (ht' : t < width K p) :
    (1 - t) • p ∉ K := by
  apply notMem_of_dist_lt_infDist (x := p)
  rw [dist_eq_norm,sub_smul,one_smul,sub_sub_cancel,norm_smul,Real.norm_of_nonneg ht.le]
  exact lt_trans (mul_lt_mul_of_pos_left (lt_add_of_pos_left _ zero_lt_one) ht)
    ((lt_div_iff₀ (by positivity : (0:ℝ) < 1 + ‖p‖)).mp (ht'.trans_le (min_le_right _ _)))

include op cv h0 cl ne in
theorem inward_data {t : ℝ} (hp : p ∈ frontier B \ K) (ht : t ∈ Ioo (0:ℝ) 1) :
    inward K p t ∈ (B \ K) ∩ outer B K ∧
      gauge B (inward K p t) = 1 - t * width K p ∧ project B (inward K p t) = p := by
  have wp := (width_pos cl ne).mpr hp.2
  have lo := mul_pos ht.1 wp
  have hi := mul_lt_of_lt_one_left wp ht.2
  have pos : 0 < 1 - t * width K p := sub_pos.mpr (hi.trans_le (min_le_left _ _))
  have gp := (gauge_eq_one_iff_mem_frontier cv (op.mem_nhds h0)).mpr hp.1
  have eq : gauge B (inward K p t) = 1 - t * width K p := by
    rw [inward,gauge_smul_of_nonneg pos.le,gp,smul_eq_mul,mul_one]
  have proj : project B (inward K p t) = p := by
    rw [project,eq,inward,inv_smul_smul₀ pos.ne']
  refine ⟨⟨⟨interior_subset ?_,inward_free lo hi⟩, ?_⟩,eq,proj⟩
  · exact (gauge_lt_one_iff_mem_interior cv (op.mem_nhds h0)).mp (eq.trans_lt (sub_lt_self 1 lo))
  · exact ⟨eq.symm ▸ pos,by rw [proj,eq]; linarith⟩

end
end Quadrisecants.Family.BoxBoundary
