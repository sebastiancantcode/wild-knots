import Quadrisecants.Windows

namespace Quadrisecants.Windows

open Set Filter Metric Realize Matching
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
variable {h : ℝ → E} {T : Set ℝ} {V : Set (ℝ × ℝ)}

/-- With the full mask every nearby matched pair in the same two time
windows is a contact. Its common direction lies on the axis because the
two visits approach from opposite sides of the chart. -/
theorem Window.open_pairs (W : Window h V) (hf : W.mask = OpeningData.Mask.full)
    (hc : ContinuousOn h T) (hn : ∀ t ∈ T, ‖h t‖ = 1)
    (htwo : ∀ v, {t ∈ T | h t = v}.encard ≤ 2) (hv : V ⊆ pairs h T) :
    IsOpen ((Subtype.val : pairs h T → ℝ × ℝ) ⁻¹' V) := by
  have c₁ : Continuous (fun q : pairs h T => q.val.1) := continuous_subtype_val.fst
  have c₂ : Continuous (fun q : pairs h T => q.val.2) := continuous_subtype_val.snd
  have ch : Continuous (fun q : pairs h T => h q.val.1) :=
    hc.comp_continuous c₁ (fun q => q.property.1.1)
  rw [isOpen_iff_mem_nhds]
  intro q hq
  obtain ⟨hi, hj, x, _, hx⟩ := W.contacts q.val hq
  have hinside := W.chart.inside x Sided.zero (W.axis _ (W.left hi) _ hx).1
    (by simp [Sided.zero])
  rw [← hx] at hinside
  have ht : Tendsto (fun p : pairs h T => h p.val.1) (𝓝 q)
      (𝓝[sphere (0 : E) 1] (h q.val.1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ch.continuousAt,
      Eventually.of_forall fun p => mem_sphere_zero_iff_norm.mpr (hn _ p.property.1.1)⟩
  filter_upwards [c₁.continuousAt (W.oi.mem_nhds hi), c₂.continuousAt (W.oj.mem_nhds hj),
    ht hinside] with p hpi hpj hφ
  obtain ⟨⟨u, y⟩, he⟩ := hφ
  have hu : h p.val.1 = W.φ u y := he.symm
  have hy : y = Sided.zero := Subtype.ext (le_antisymm
    (W.down _ hpj u y (p.property.2.2.symm.trans hu)) (W.up _ hpi u y hu))
  rw [hy] at hu
  have active : 0 < W.mask.val u := by rw [hf]; exact zero_lt_one
  obtain ⟨r, hr, heq⟩ := (W.axis _ (W.left hpi) u hu).2 active
  change p.val ∈ V
  exact (unique_pair htwo (hv hr) p.property heq) ▸ hr

end Quadrisecants.Windows
