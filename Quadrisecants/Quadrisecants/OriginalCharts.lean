import Quadrisecants.History
import Quadrisecants.LocalPhase
import Quadrisecants.ContactChart
import Quadrisecants.Peel

/-!
# Flatness from charts before any opening

Only compact components confined to one sufficiently small punctured interval
need charts. They are tested on the original angular projection. The history
of the openings and the second phase are supplied by the construction.
-/

namespace Quadrisecants.OriginalCharts

open Set Angular EndsOfPairs Families Obstruction Pipeline Windows
open Matching Stages ClopenPairs OpeningData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {γ : ℝ → E} {B b : ℝ}

theorem flat (hs : Planar.Separates E) (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : AtMostTwo γ B) (hb : 0 < b)
    (hcharts : ∀ C ∈ compacts γ B, used C ⊆ domain b →
      Nonempty (ContactChart.Chart (look γ) (domain B) C)) :
    Wild.FlatAt (γ '' Icc (-B) B) (γ 0) := by
  have h0 : Peel.centered γ 0 = 0 := sub_self _
  have hc' : ContinuousOn (Peel.centered γ) (Icc (-B) B) := hc.sub continuousOn_const
  have hi' : InjOn (Peel.centered γ) (Icc (-B) B) :=
    fun _ hat _ hbt e => hi hat hbt (sub_left_inj.mp e)
  have heq : look (Peel.centered γ) = look γ := by
    funext t
    simp [look,angular,Peel.centered]
  have ht' : AtMostTwo (Peel.centered γ) B := by unfold AtMostTwo; rwa [heq]
  have ht : TwoVisits γ B := by
    intro v
    refine (encard_mono ?_).trans (htwo v)
    exact fun _ h => ⟨dom_subset h.1,h.2⟩
  let M := Agreement.system h0 B
  refine LocalPhase.flat hs hB hc hi ht (Peel.shifted γ M) ?_ hb ?_
  · intro e he
    have hv : look ((Peel.shifted γ M).H e ∘ γ) = look (e ∘ Peel.centered γ) := by
      funext t
      change Columns.direction (e (Peel.centered γ t) + γ 0 - (e (Peel.centered γ 0) + γ 0)) =
        Columns.direction (e (Peel.centered γ t) - e (Peel.centered γ 0))
      rw [add_sub_add_right_eq_sub]
    have hk := Agreement.keeps (B := B) (e := e) h0 he
    change rayPairs (Peel.centered γ) B \ ⋃₀ compacts (Peel.centered γ) B ⊆
      rayPairs (e ∘ Peel.centered γ) B at hk
    unfold rayPairs compacts look at hk ⊢
    unfold look at heq hv
    rw [heq] at hk
    rwa [hv]
  · intro C hC hlocal
    obtain ⟨D⟩ := hcharts C hC hlocal
    have hz : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
    have ha : ContinuousOn (look γ) (domain B) := (continuousOn_angular hc hi hz).mono dom_subset
    have hn : ∀ x ∈ domain B, ‖look γ x‖ = 1 := fun _ h => norm_angular hi hz (dom_subset h)
    obtain ⟨V,hCV,hV,W,hK,hf⟩ := D.window ha (component_subset hC.1) ht
    have hbl : Blocks (look γ) (domain B) V :=
      ⟨hV,W.compact_pairs hf hK ht hV,W.open_pairs hf ha hn ht hV⟩
    refine ⟨V,hCV,hbl.openRel,Peel.shifted_canOpen γ M ?_⟩
    have hw' : ∃ W : Window (look (Peel.centered γ)) V, W.K ⊆ domain B ∧
        W.mask = Mask.full := by rw [heq]; exact ⟨W,hK,hf⟩
    obtain ⟨W',hk',hf'⟩ := hw'
    exact Agreement.can_open h0 hB hc' hi' ht' (by rw [heq]; exact hbl) W' hk' hf'

end Quadrisecants.OriginalCharts
