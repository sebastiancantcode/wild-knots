import Quadrisecants.SphericalSeparation
import Quadrisecants.Reindex
import Quadrisecants.Recurrence
import Quadrisecants.Confined
import Quadrisecants.Annuli

/-!
# Whole compact components at separated scales

Assume only the setwise straightening theorem for a planar arc.
At a nonflat point of a space curve with at most two visits per
direction, entire compact components of double pairs recur. All
parameters of each selected component are closer to zero than any
parameter of the preceding component.
-/

namespace Quadrisecants.Scales

open Set Filter Families EndsOfPairs Wild Local
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

def Separated (γ : ℝ → E) (B : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (C : ℕ → Set (ℝ × ℝ)),
    r 0 = B ∧ Function.Injective C ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ n : ℕ, 0 < r (n+1) ∧ r (n+1) < r n / 2 ∧ C n ∈ compacts γ B ∧
      ∀ x ∈ used (C n), r (n+1) < |x| ∧ |x| < r n

variable [FiniteDimensional ℝ E]

theorem planar (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem) :
    Planar.Separates E :=
  Slit.separates hd (Slit.reindex hs)

theorem confined (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) (htwo : TwoVisits γ B)
    {F : Set (Set (ℝ × ℝ))} (hF : F.Finite) {b : ℝ} (hb : 0 < b) :
    ∃ C ∈ compacts γ B, C ∉ F ∧ used C ⊆ domain b := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  obtain ⟨D,hd',hh⟩ := confine htwo b
  obtain ⟨C,hC,hn,h⟩ := Planar.compact_recurs (planar hd hs) hB hc hi hw htwo
    (hF.union (finite_of_encard_le_coe (k := 2) hd')) hb
  exact ⟨C,hC,fun h' => hn (.inl h'),hh C hC (fun h' => hn (.inr h')) h⟩

theorem separated (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) (htwo : TwoVisits γ B) :
    Separated γ B := by
  apply annuli hB
  intro b hb
  obtain ⟨C,hC,_,h⟩ := confined hd hs hB hc hi hw htwo finite_empty hb
  exact ⟨C,hC,h⟩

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
      Separated γ B := by
  have : Nontrivial E := Module.finrank_pos_iff.mp
    (show 0 < Module.finrank ℝ E by rw [hd]; decide)
  rcases Recurrence.local_arc hk hp hu with h | ⟨γ,B,hB,hc,hi,h0,sub,he,hw⟩
  · exact .inl h
  exact .inr ⟨γ,B,hB,hc,hi,h0,sub,he,Recurrence.recurring hB hc hi hw he,
    separated hd hs hB hc hi hw (visits_of_empty hB hi he)⟩

end Quadrisecants.Scales
