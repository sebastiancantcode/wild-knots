import Quadrisecants.EndCollarExterior
import Quadrisecants.EndCollarSelection
import Quadrisecants.EndCollarReduction

/-!
# The compactification input for actual one- and two-ball cuts

The retained set is the part of the original parameter interval
between the centers which remains in the exterior. A center itself
cannot survive, so the discarded set is compact. The only additional
input at this stage concerns the compactification of the cut space.
-/

namespace Quadrisecants.EndCollar
open Set Metric Filter CutBall
open scoped Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {f : ℝ → Y} {a b p : ℝ} {U : Set Y}

namespace Window
variable (W : Window a b p)

def retained (f : ℝ → Y) (B : W.sites → CutBall (f '' Icc a b)) : Set Y :=
  exterior B ∩ f '' W.kept

theorem retained_sub (B : W.sites → CutBall (f '' Icc a b)) :
    W.retained f B ⊆ exterior B ∩ f '' Icc a b :=
  inter_subset_inter_right _ (image_mono inter_subset_left)

theorem compact_discard (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    {B : W.sites → CutBall (f '' Icc a b)} (center : ∀ i, (B i).center = f i) :
    IsCompact ((exterior B ∩ f '' Icc a b) \ W.retained f B) := by
  let D := Icc a b ∩ (Ioo W.c W.d)ᶜ
  have eq : (exterior B ∩ f '' Icc a b) \ W.retained f B = exterior B ∩ f '' D := by
    ext y
    constructor
    · rintro ⟨⟨hy,t,ht,rfl⟩,miss⟩
      exact ⟨hy,t,⟨ht,fun h => miss ⟨hy,t,⟨ht,Ioo_subset_Icc_self h⟩,rfl⟩⟩,rfl⟩
    · rintro ⟨hy,t,⟨ht,off⟩,rfl⟩
      refine ⟨⟨hy,mem_image_of_mem _ ht⟩,?_⟩
      rintro ⟨_,u,hu,eq⟩
      obtain rfl := hi hu.1 ht eq
      have site : u ∈ W.sites := by
        refine ⟨?_,ht⟩
        rcases hu.2.1.eq_or_lt with e|e
        · exact Or.inl e.symm
        exact Or.inr (hu.2.2.eq_or_lt.resolve_right fun r => off ⟨e,r⟩)
      let i : W.sites := ⟨u,site⟩
      exact mem_exterior.mp hy i ((center i) ▸ (B i).center_mem)
  rw [eq]
  exact ((isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl).image_of_continuousOn
    (hf.mono inter_subset_left)).inter_left (exterior_closed B)

end Window

/-- The implication to be provided by the geometric compactification
theorems for a compact ambient three-sphere. -/
def CompactifyCuts (Y : Type*) [MetricSpace Y] : Prop :=
  ∀ (f : ℝ → Y) (a b p : ℝ), a < b → ContinuousOn f (Icc a b) →
    InjOn f (Icc a b) → p ∈ Icc a b → ∀ (W : Window a b p)
      (B : W.sites → CutBall (f '' Icc a b)),
      (∀ i, (B i).center = f i) → (∀ i, Disjoint (B i).solid {f a,f p,f b}) →
      Pairwise (fun i j => Disjoint (B i).solid (B j).solid) →
      let M := exterior B \ W.retained f B
      FiniteEnds M (TestPair M) → SphericalEnd M

theorem admitsCut_of_dense [CompactSpace Y] (compactify : CompactifyCuts Y)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (dense : DenseCharts f a b) (hp : p ∈ Icc a b) (ou : IsOpen U) (mem : f p ∈ U) :
    AdmitsCut (f '' Icc a b) (f p) U := by
  obtain ⟨W,sub,charts⟩ := window_of_dense dense hf hp (ou.mem_nhds mem)
  obtain ⟨B,center,small,sep⟩ := W.select hi hp ou sub charts
  have miss : ∀ i, Disjoint (B i).solid {f a,f p,f b} :=
    fun i => disjoint_left.mpr fun _ h => (small i h).2
  have near : f p ∈ interior (exterior B) :=
    exterior_near fun i h => disjoint_left.mp (miss i) h (Or.inr (Or.inl rfl))
  have kept : p ∈ W.kept := ⟨hp,W.left.le,W.right.le⟩
  have dis := W.compact_discard hf hi center
  have jk := W.retained_sub B
  exact ⟨exterior B,W.retained f B,(exterior_closed B).isCompact,near,
    ⟨interior_subset near,mem_image_of_mem _ kept⟩,jk,fun _ h => sub h.2,dis,
    attachments sep jk dis,compactify f a b p hab hf hi hp W B center miss sep⟩

end
end Quadrisecants.EndCollar
