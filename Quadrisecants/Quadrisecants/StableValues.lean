import Quadrisecants.BoundaryClass
import Quadrisecants.Essential

/-! A whole ball of values is forced by the boundary map alone. -/

namespace Quadrisecants.Family.Patch

open Set Spin Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K} (P : Patch w L U)

theorem contractible : ContractibleSpace P.solid := by
  have h : Convex ℝ P.solid := ((convex_Icc _ _).prod (convex_Icc _ _)).prod (convex_Icc _ _)
  obtain ⟨i,e⟩ := w.nonempty
  exact h.contractibleSpace ⟨(i,0), interior_subset (P.core e), neg_nonpos.mpr P.height.1.le,
    P.height.1.le⟩

theorem small_ball : ∃ r > (0:ℝ), ∀ x, P.boundary x ∉ ball 0 r := by
  have k := P.compact_edge.image_of_continuousOn
    (P.cont.mono P.compact.isClosed.frontier_subset)
  have off : 0 ∈ (P.mapPoint '' frontier P.solid)ᶜ := by
    rintro ⟨x,hx,e⟩
    exact P.edge_ne hx e
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (k.isClosed.isOpen_compl.mem_nhds off)
  exact ⟨r,hr,fun x e => sub e ⟨x,x.property,rfl⟩⟩

/-- The same map to the punctured three-space detects every value in
a sufficiently small ball, by translating the boundary through that ball. -/
theorem stable :
    ∃ (r : ℝ) (χ : E → ℂ × ℝ), 0 < r ∧ Continuous χ ∧ (∀ y, χ y = 0 ↔ y = 0) ∧
      (∀ x, P.boundary x ∉ ball 0 r) ∧
      ∀ y ∈ ball 0 r, ¬ Section (fun x => χ (P.boundary x - y)) := by
  let _ : CompactSpace (frontier P.solid) := isCompact_iff_compactSpace.mp P.compact_edge
  obtain ⟨χ,cχ,hχ,ob⟩ := P.obstruction
  obtain ⟨r,hr,far⟩ := P.small_ball
  refine ⟨r,χ,hr,cχ,hχ,far,?_⟩
  intro y hy
  let F := fun v : ↥(frontier P.solid) × unitInterval =>
    χ (P.boundary v.1 - (v.2:ℝ) • y)
  have cf : Continuous F := cχ.comp ((P.continuous_boundary.comp continuous_fst).sub
    (continuous_snd.subtype_val.smul continuous_const))
  have nf (v) : F v ≠ 0 := by
    intro e
    have eq := sub_eq_zero.mp ((hχ _).mp e)
    apply far v.1
    rw [eq,mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg v.2.property.1]
    rw [mem_ball, dist_zero_right] at hy
    exact (mul_le_of_le_one_left (norm_nonneg _) v.2.property.2).trans_lt hy
  have tr := transport F cf nf
  simp only [F,show ((0:unitInterval):ℝ) = 0 from rfl,
    show ((1:unitInterval):ℝ) = 1 from rfl,zero_smul,one_smul,sub_zero] at tr
  exact fun h => ob (tr.mpr h)

/-- Every continuous filling of the boundary covers the same small ball. -/
theorem essential :
    ∃ r > (0:ℝ), (∀ x ∈ frontier P.solid, P.mapPoint x ∉ ball 0 r) ∧
      ∀ g : Base × ℝ → E, ContinuousOn g P.solid → EqOn g P.mapPoint (frontier P.solid) →
        ball 0 r ⊆ g '' P.solid := by
  let _ : CompactSpace (frontier P.solid) := isCompact_iff_compactSpace.mp P.compact_edge
  let _ : ContractibleSpace P.solid := P.contractible
  obtain ⟨r,χ,hr,cχ,hχ,far,obs⟩ := P.stable
  refine ⟨r,hr,fun x hx => far ⟨x,hx⟩,?_⟩
  intro g cg hg y hy
  by_contra miss
  let i : ↥(frontier P.solid) → P.solid := fun x => ⟨x,P.edge_mem x.property⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have contg : Continuous (fun x : P.solid => g x) :=
    cg.comp_continuous continuous_subtype_val fun x => x.property
  apply no_extension i ci _ (obs y hy)
  refine ⟨fun x => χ (g x - y), cχ.comp (contg.sub continuous_const),?_,?_⟩
  · intro x e
    exact miss ⟨x,x.property,sub_eq_zero.mp ((hχ _).mp e)⟩
  · intro x
    change χ (g x - y) = _
    rw [hg x.property]
    rfl

end Quadrisecants.Family.Patch

