import Quadrisecants.SeparatorCut
import Quadrisecants.FiniteSubarc
import Quadrisecants.EndCollarComplete

/-!
# A reduction of the marked quadrisecant conjecture

The passage to an interior subarc supplies both of its endpoints
with an extension. The local secant construction is only applied at
interior parameters of the original arc.
-/
namespace Quadrisecants.Wild
open Set Metric Local Face Family EndCollar
noncomputable section
universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] (hd : Module.finrank ℝ E = 3)
  (disk : DiskTheorem (sphere (0:E) 1)) (ind : Indicate.GridCriterion)
  (cannon : CannonCriterion E) (tree : TreeForIndicable.{u}) (cuts : SmallCuts E)
  (ends : CompactificationCriterion)

include hd disk ind cannon tree cuts ends

theorem straightening_of_cuts : ArcStraightening E := by
  intro f a t b at' tb hf hi hm
  obtain ⟨c,ac,ct⟩ := exists_between at'
  obtain ⟨d,td,db⟩ := exists_between tb
  have cd := ct.trans td
  have s := Icc_subset_Icc ac.le db.le
  have no : marked (f '' Icc c d) = ∅ :=
    eq_empty_of_forall_notMem fun _ h => notMem_empty _ (hm.subset
      (marked_mono (image_mono s) h))
  have regions : ∀ p ∈ f '' Icc c d, ¬ FlatAt (f '' Icc c d) p →
      FiniteAt (f '' Icc c d) p := by
    rintro _ ⟨z,hz,rfl⟩ _
    have iz : z ∈ Ioo a b := ⟨ac.trans_le hz.1,hz.2.trans_lt db⟩
    exact (finite_interior hd disk ind cannon tree cuts hf hi hm iz).subarc hd hf hi s
  exact (flatAt_congr (germ_of_subarc hf hi s ⟨ct,td⟩)).mp
    (flat_of_boxes hd disk (box_condition_of_grid hd disk ind) cannon ends cd
      (hf.mono s) (hi.mono s) no regions t ⟨ct,td⟩)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S] {k : S → E}

theorem infinite_of_cuts (hk : Topology.IsEmbedding k)
    (hw : (wildSet (range k)).Nonempty) : (marked (range k)).Infinite :=
  infinite_of_straightening (straightening_of_cuts hd disk ind cannon tree cuts ends) hk hw

omit cuts in
theorem infinite_of_bands (bands : LevelBands E) (hk : Topology.IsEmbedding k)
    (hw : (wildSet (range k)).Nonempty) : (marked (range k)).Infinite :=
  infinite_of_cuts hd disk ind cannon tree (smallCuts_of_bands hd bands) ends hk hw

end
end Quadrisecants.Wild
