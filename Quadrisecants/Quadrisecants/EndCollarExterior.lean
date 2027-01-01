import Quadrisecants.EndCollarPole

/-!
# The exterior of disjoint straight chart balls

Each point of the retained subset outside the interior of the
exterior belongs to one rim. Other balls and discarded parts of
the arc can be omitted from the local chart.
-/

namespace Quadrisecants.EndCollar.CutBall
open Set Metric Filter
open scoped Topology
noncomputable section

variable {Y ι : Type*} [MetricSpace Y] {K J : Set Y} {y : Y}

def exterior (B : ι → CutBall K) : Set Y := (⋃ i, (B i).hole)ᶜ

theorem exterior_closed (B : ι → CutBall K) : IsClosed (exterior B) :=
  (isOpen_iUnion fun i => (B i).isOpen).isClosed_compl

theorem mem_exterior {B : ι → CutBall K} :
    y ∈ exterior B ↔ ∀ i, y ∉ (B i).hole :=
  ⟨fun h i hi => h (mem_iUnion.mpr ⟨i,hi⟩),fun h hy => by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact h i hi⟩

variable [Finite ι] {B : ι → CutBall K}

theorem exterior_near (miss : ∀ i, y ∉ (B i).solid) : y ∈ interior (exterior B) := by
  apply mem_interior_iff_mem_nhds.mpr
  have near : ∀ᶠ z in 𝓝 y, ∀ i, z ∉ (B i).solid := eventually_all.mpr fun i =>
    (B i).compact.isClosed.isOpen_compl.mem_nhds (miss i)
  filter_upwards [near] with z hz
  exact mem_exterior.mpr fun i hi => hz i ((B i).hole_subset hi)

theorem exterior_at (sep : Pairwise (fun i j => Disjoint (B i).solid (B j).solid))
    (i : ι) (h : y ∈ (B i).solid) :
    (B i).holeᶜ =ᶠ[𝓝 y] exterior B := by
  have near : ∀ᶠ z in 𝓝 y, ∀ j, i ≠ j → z ∉ (B j).solid := by
    apply eventually_all.mpr
    intro j
    by_cases ij : i = j
    · exact Eventually.of_forall fun _ e => (e ij).elim
    have miss : y ∉ (B j).solid := disjoint_left.mp (sep ij) h
    filter_upwards [(B j).compact.isClosed.isOpen_compl.mem_nhds miss] with z hz
    exact fun _ => hz
  filter_upwards [near] with z hz
  refine ⟨fun hn => mem_exterior.mpr (fun j hj => ?_),fun hu => mem_exterior.mp hu i⟩
  by_cases eq : i = j
  · exact hn (eq.symm ▸ hj)
  exact hz j eq ((B j).hole_subset hj)

theorem attachments (sep : Pairwise (fun i j => Disjoint (B i).solid (B j).solid))
    (sub : J ⊆ exterior B ∩ K) (dis : IsCompact ((exterior B ∩ K) \ J)) :
    ∀ y ∈ J \ interior (exterior B), NormalChart (exterior B \ J) y (Ici 0) := by
  intro y hy
  have some : ∃ i, y ∈ (B i).solid := by
    by_contra! h
    exact hy.2 (exterior_near h)
  obtain ⟨i,hi⟩ := some
  have m := sub hy.1
  have rim : y ∈ (B i).rim := (B i).rim_eq.symm.subset ⟨hi,mem_exterior.mp m.1 i⟩
  exact (B i).normal_at rim m.2 (exterior_at sep i hi) sub dis hy.1

end
end Quadrisecants.EndCollar.CutBall
