import Quadrisecants.SeparatorSelect
import Quadrisecants.OpenCutConnected
import Quadrisecants.FiniteInterior
import Quadrisecants.CutHeight

/-! Only components of the band meeting the arc need a group
calculation. The punctured component selected by parallel transport
serves both for the local and the global cover. -/
namespace Quadrisecants
open Set Metric EndCollar Family Separator
noncomputable section
universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K A B : Set E} {I : Type*} {W : I → Set E}

def SimplePunctures (K : Set E) (W : I → Set E) : Prop :=
  ∀ i, (W i ∩ K).Nonempty →
    ∀ o : ↥(W i \ K), (∃ T : Type u, Nonempty (FundamentalGroup _ o ≃* FreeGroup T)) ∧
      Group.FG (FundamentalGroup _ o)

variable [FiniteDimensional ℝ E]

theorem Separator.Band.cut (hd : Module.finrank ℝ E = 3) (P : ParamArc K)
    (b : Band A B W) (simple : SimplePunctures K W) {R r : ℝ} (pos : 0 < R)
    (out : ∃ p ∈ K, p ∉ ball (0:E) R) (hr : 0 < r) (le : r ≤ R)
    (sub : A ⊆ ball 0 r) (hp : (0:E) ∈ A) :
    ∃ C D : Set E, OpenCut P R C D ∧ (0:E) ∈ C ∧ C ⊆ ball 0 r := by
  obtain ⟨q,hq,oq⟩ := out
  have miss : q ∉ ball (0:E) r := fun h => oq (ball_subset_ball le h)
  have ext := LiftedSplit.Grid.Twist.ball_exterior hd hr miss
  have pc : IsPreconnected K := by
    rw [← P.image]
    exact isPreconnected_Icc.image _ P.cont
  obtain ⟨C,D,oc,od,cp,sub',cov,i,wi,hit⟩ := b.select sub ext pc P.zero_mem hq hp miss
  have meet : (C \ K) ∩ (D \ K) = W i \ K := by
    rw [← wi]
    ext x
    simp only [mem_sdiff,mem_inter_iff]
    tauto
  have path := P.path_connected hd (b.opens i) (b.connected i) (hit.mono inter_subset_left)
  have eq : (C \ K) ∪ (D \ K) = univ \ K := by
    rw [← union_sdiff_distrib,cov]
  refine ⟨C,D \ K,OpenCut.of_overlap hd P pos ⟨q,hq,oq⟩ oc (od.sdiff P.closed)
    (sub'.trans (ball_subset_ball le)) eq ?_ ?_ ?_,cp,sub'⟩
  · rwa [meet]
  · rw [meet]
    exact fun o => (simple i hit o).1
  · rw [meet]
    exact fun o => (simple i hit o).2

def LevelBands (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ {K : Set E} (_P : ParamArc K) {r : ℝ}, 0 < r →
    (∃ p ∈ K, p ∉ ball (0:E) r) → CutHeight K (0:E) (ball 0 r) →
    ∃ (A B : Set E) (I : Type u) (W : I → Set E),
      Band A B W ∧ SimplePunctures K W ∧ A ⊆ ball 0 r ∧ (0:E) ∈ A

theorem smallCuts_of_bands (hd : Module.finrank ℝ E = 3) (h : LevelBands E) : SmallCuts E := by
  intro K P hp dense R pos out ε he
  let r := min R ε
  have hr : 0 < r := lt_min pos he
  have le : r ≤ R := min_le_left _ _
  obtain ⟨p,hp',miss⟩ := out
  obtain ⟨H⟩ := P.cutHeight hd hp dense isOpen_ball (mem_ball_self hr)
  obtain ⟨A,B,I,W,b,s,sub,mem⟩ :=
    h P hr ⟨p,hp',fun hx => miss (ball_subset_ball le hx)⟩ H
  obtain ⟨C,D,c,m,i⟩ := b.cut hd P s pos ⟨p,hp',miss⟩ hr le sub mem
  exact ⟨C,D,c,m,i.trans (ball_subset_ball (min_le_right _ _))⟩

end
end Quadrisecants
