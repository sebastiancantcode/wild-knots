import Quadrisecants.EndCollarIntervals
import Quadrisecants.EndCollarDiameter
import Quadrisecants.EndCollarDense

/-!
# The one- and two-ball compactification criterion

Only an embedded compact arc with closed balls attached at endpoints
is passed to the external three-manifold implication. In particular,
the compactification statement does not involve dense flatness or
the finite containment argument.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Wild CutBall
noncomputable section

variable {Y : Type*} [MetricSpace Y] {f : ℝ → Y} {a b p : ℝ} {W : Window a b p}
  {B : W.sites → CutBall (f '' Icc a b)}

theorem Intervals.attachment (D : Intervals f W B) (hab : a < b) (i : W.sites) :
    ∃ x ∈ ({f D.lo,f D.hi} : Set Y), x ∈ (B i).rim ∧
      (B i).solid ∩ f '' Icc D.lo D.hi = {x} := by
  have lh := (D.nondegenerate hab).le
  have sub := Icc_subset_Icc D.low.1 D.high.2.2
  have face : ∃ t ∈ ({D.lo,D.hi} : Set ℝ),
      Icc (D.lower i) (D.upper i) ∩ Icc D.lo D.hi = {t} := by
    rcases i.property.1 with c|d
    · refine ⟨D.lo,Or.inl rfl,?_⟩
      have cut := D.left_eq (i := i) c
      ext t
      refine ⟨fun h => le_antisymm (h.1.2.trans cut.symm.le) h.2.1,?_⟩
      rintro (rfl : t = D.lo)
      exact ⟨⟨((D.left i).trans (D.right i)).le.trans cut.symm.le,cut.le⟩,left_mem_Icc.mpr lh⟩
    refine ⟨D.hi,Or.inr rfl,?_⟩
    have cut := D.right_eq (i := i) d
    ext t
    refine ⟨fun h => le_antisymm h.2.2 (cut.le.trans h.1.1),?_⟩
    rintro (rfl : t = D.hi)
    exact ⟨⟨cut.symm.le,cut.le.trans ((D.left i).trans (D.right i)).le⟩,right_mem_Icc.mpr lh⟩
  obtain ⟨t,ht,hit⟩ := face
  have eq : (B i).solid ∩ f '' Icc D.lo D.hi = {f t} := by
    rw [← inter_eq_right.mpr (image_mono (f := f) sub),← inter_assoc,D.solid,
      ← D.inj.image_inter (Icc_subset_Icc (D.start i).le (D.stop i).le) sub,hit,image_singleton]
  have inside := eq.symm.subset (mem_singleton (f t))
  have out := D.retained_eq.symm.subset inside.2
  exact ⟨f t,ht.imp (congrArg f) (congrArg f),
    (B i).rim_eq.symm.subset ⟨inside.1,mem_exterior.mp out.1 i⟩,eq⟩

/-- A geometric hypothesis for a compact arc and one or two disjoint
balls, each meeting the arc at a single endpoint on its rim. -/
def AttachedCompactification (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (f : ℝ → Y) (u v : ℝ), u < v → ContinuousOn f (Icc u v) → InjOn f (Icc u v) →
    ∀ (ι : Type) [Finite ι] (K : Set Y) (B : ι → CutBall K),
    (∃ i j : ι, ∀ k, k = i ∨ k = j) →
    Pairwise (fun i j => Disjoint (B i).solid (B j).solid) →
    (∀ i, ∃ x ∈ ({f u,f v} : Set Y), x ∈ (B i).rim ∧
      (B i).solid ∩ f '' Icc u v = {x}) →
    let M := exterior B \ f '' Icc u v
    FiniteEnds M (TestPair M) → SphericalEnd M

theorem AttachedCompactification.cuts (h : AttachedCompactification Y) :
    CompactifyCuts Y := by
  intro f a b p hab hf hi hp W B center miss sep
  choose l r hl left right hr solid hole using fun i => (B i).diameter hf hi (W.interior_sites i)
    (center i) (fun g => disjoint_left.mp (miss i) g (Or.inl rfl))
      (fun g => disjoint_left.mp (miss i) g (Or.inr (Or.inr rfl)))
  let D : Intervals f W B := ⟨hi,hp,fun i g => disjoint_left.mp (miss i) g (Or.inr (Or.inl rfl)),
    l,r,hl,left,right,hr,solid,hole⟩
  have sub := Icc_subset_Icc D.low.1 D.high.2.2
  rw [D.retained_eq]
  exact h f D.lo D.hi (D.nondegenerate hab) (hf.mono sub) (hi.mono sub)
    ↥W.sites _ B (W.two_sites hab) sep (D.attachment hab)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : ℝ → E}

/-- Flatness on the full interior, conditional on Cannon's criterion,
the geometric compactification implication, density and containment. -/
theorem flat_of_attachments (hd : Module.finrank ℝ E = 3) (cannon : CannonCriterion E)
    (compactify : AttachedCompactification AmbientSphere)
    (hab : a < b) (hf : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (dense : DenseFlat g a b)
    (regions : ∀ p ∈ g '' Icc a b, ¬ FlatAt (g '' Icc a b) p → FiniteAt (g '' Icc a b) p) :
    ∀ t ∈ Ioo a b, FlatAt (g '' Icc a b) (g t) :=
  flat_of_dense hd cannon compactify.cuts hab hf hi dense regions

end
end Quadrisecants.EndCollar
