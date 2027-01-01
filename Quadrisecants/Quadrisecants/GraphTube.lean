import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

namespace Quadrisecants.Face

open Set Metric

/-- A uniform closed strip along a compact graph fits inside any open
neighborhood, even after extending the parameter interval at both ends. -/
theorem graph_tube {g : ℝ → ℝ} (cg : Continuous g) {s d : ℝ} (sd : s ≤ d)
    {W : Set (ℝ × ℝ)} (hw : IsOpen W) (hc : ∀ x ∈ Icc s d, (x,g x) ∈ W) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Icc (s - δ) (d + δ), ∀ y ∈ Icc (g x - δ) (g x + δ),
      (x,y) ∈ W := by
  let f (p : ℝ × ℝ) := (p.1, g p.1 + p.2)
  have cf : Continuous f :=
    continuous_fst.prodMk ((cg.comp continuous_fst).add continuous_snd)
  have hs : Icc s d ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' W := by
    rintro ⟨x,u⟩ ⟨hx,hu⟩
    have e : u = 0 := hu
    change (x,g x + u) ∈ W
    simpa only [e,add_zero] using hc x hx
  obtain ⟨δ,hδ,sub⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open
    (hw.preimage cf) hs
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy
  let a := max s (x - δ)
  have ha : a ∈ Icc s d := ⟨le_max_left _ _,max_le sd (by linarith only [hx.2])⟩
  have hx' : a ≤ x + δ := max_le (by linarith only [hx.1]) (by linarith only [hδ])
  have h : (x,y - g x) ∈ f ⁻¹' W := by
    apply sub
    refine mem_cthickening_of_dist_le _ (a,0) _ _ ⟨ha,rfl⟩ ?_
    simp only [Prod.dist_eq,Real.dist_eq,sub_zero,max_le_iff,abs_le]
    have : x - δ ≤ a := le_max_right _ _
    constructor <;> constructor <;> linarith only [hx',this,hy.1,hy.2]
  simpa only [mem_preimage,f,add_sub_cancel] using h

end Quadrisecants.Face
