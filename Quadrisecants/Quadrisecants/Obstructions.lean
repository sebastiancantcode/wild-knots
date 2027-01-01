import Quadrisecants.Scales
import Quadrisecants.OriginalCharts

/-!
# Repeated failure of separation on a fixed arc

On the branch without local quadrisecants, nonflatness forces a sequence
of disjoint parameter annuli. Each contains an entire compact component
for which no single chart can separate the two visits as specified in
'ContactChart.Chart'.
-/

namespace Quadrisecants.Obstructions

open Set Filter Families EndsOfPairs Wild Local Windows
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

def Resistant (γ : ℝ → E) (B : ℝ) (C : Set (ℝ × ℝ)) : Prop :=
  ¬Nonempty (ContactChart.Chart (look γ) (domain B) C)

def Recurring (γ : ℝ → E) (B : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (C : ℕ → Set (ℝ × ℝ)),
    r 0 = B ∧ Function.Injective C ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ n : ℕ, 0 < r (n+1) ∧ r (n+1) < r n / 2 ∧ C n ∈ compacts γ B ∧
      Resistant γ B (C n) ∧
      ∀ x ∈ used (C n), r (n+1) < |x| ∧ |x| < r n

variable [FiniteDimensional ℝ E]

theorem recurring (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) (htwo : AtMostTwo γ B) :
    Recurring γ B := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  apply annuli_with (Resistant γ B) hB
  intro b hb
  by_contra h
  apply hw
  apply OriginalCharts.flat (Scales.planar hd hs) hB hc hi htwo hb
  intro C hC hsub
  exact Classical.byContradiction fun hn => h ⟨C,hC,hn,hsub⟩

/-- The components are on a single fixed arc inside the prescribed
neighborhood. Both the order obstruction and the separated sequence
hold there, with no assertion that their witnesses coincide. -/
theorem local_alternatives (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S]
    {k : S → E} (hk : Topology.IsEmbedding k) {p : E} (hp : p ∈ wildSet (range k))
    {U : Set E} (hu : U ∈ 𝓝 p) :
    (marked (range k ∩ U)).Infinite ∨
    ∃ (γ : ℝ → E) (B : ℝ), 0 < B ∧ ContinuousOn γ (Icc (-B) B) ∧
      InjOn γ (Icc (-B) B) ∧ γ 0 = p ∧ γ '' Icc (-B) B ⊆ range k ∩ U ∧
      marked (γ '' Icc (-B) B) = ∅ ∧ (Recurrence.Inversions γ B ∨ Recurrence.Crossings γ B) ∧
      Recurring γ B := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  rcases Recurrence.local_arc hk hp hu with h | ⟨γ,B,hB,hc,hi,h0,sub,he,hw⟩
  · exact .inl h
  exact .inr ⟨γ,B,hB,hc,hi,h0,sub,he,Recurrence.recurring hB hc hi hw he,
    recurring hd hs hB hc hi hw (Angular.fiber_encard_le_two hi ⟨neg_nonpos.mpr hB.le,hB.le⟩ he)⟩

end Quadrisecants.Obstructions
