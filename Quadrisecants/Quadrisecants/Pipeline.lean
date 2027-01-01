import Quadrisecants.Schedule
import Quadrisecants.FoldCover
import Quadrisecants.Limits

/-!
# From individual openings to a flat neighbourhood

The state may include any chart data needed at the next step. Only the
finite, arbitrarily small change in a state is supplied as a hypothesis.
Compact exhaustion, inverse control and passage of the exact coincidence
relation to an ambient homeomorphism are handled here.
-/
noncomputable section

namespace Quadrisecants.Pipeline

open Set Filter
open Quadrisecants.Angular Quadrisecants.Families Quadrisecants.Obstruction
open scoped Topology

abbrev Times (c : ℝ) := ↥(punctured (-c) c 0)

variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B c : ℝ}

def view (γ : ℝ → E) (c : ℝ) (e : E ≃ₜ E) (t : Times c) :=
  look (e ∘ γ) t

/-- The only geometric step requested of a patch U. All earlier
separations survive. The choice of scale is completely free. -/
def CanOpen (γ : ℝ → E) (c : ℝ) (H : S → E ≃ₜ E) (Good : S → Prop)
    (U : Set (ℝ × ℝ)) : Prop :=
  ∀ s, Good s → ∀ ε : ℝ, 0 < ε → ∃ z, Good z ∧
    Disjoint (rayPairs (H z ∘ γ) c) U ∧
    (∀ u v, view γ c (H s) u ≠ view γ c (H s) v →
      view γ c (H z) u ≠ view γ c (H z) v) ∧
    (∀ u, dist (view γ c (H s) u) (view γ c (H z) u) ≤ ε) ∧
    (∀ x, dist (H s x) (H z x) ≤ ε)

theorem canOpen_empty (γ : ℝ → E) (c : ℝ) (H : S → E ≃ₜ E) (Good : S → Prop) :
    CanOpen γ c H Good ∅ := by
  intro s hs ε h
  exact ⟨s,hs,by simp,fun _ _ => id,fun _ => by simpa using h.le,
    fun _ => by simpa using h.le⟩

variable [FiniteDimensional ℝ E]

/-- The target family can consist of whole components, or only parts of them. -/
structure Clears (γ : ℝ → E) (c : ℝ) (A : Set (Set (ℝ × ℝ))) (e : E ≃ₜ E) : Prop where
  radius : ∀ t ∈ Icc (-c) c, ‖e (γ t) - e (γ 0)‖ = ‖γ t - γ 0‖
  subset : rayPairs (e ∘ γ) c ⊆ rayPairs γ c
  avoids : ∀ C ∈ A, Disjoint (rayPairs (e ∘ γ) c) C

theorem realize_steps (A : Set (Set (ℝ × ℝ))) (hb : 0 < c)
    (hc : ContinuousOn γ (Icc (-c) c)) (hi : InjOn γ (Icc (-c) c))
    (H : S → E ≃ₜ E) (Good : S → Prop) (s₀ : S)
    (h₀ : Good s₀) (hid : H s₀ = Homeomorph.refl E)
    (huc : ∀ s, Good s → UniformContinuous (H s).symm)
    (hrad : ∀ s, Good s → ∀ t ∈ Icc (-c) c, ‖H s (γ t) - H s (γ 0)‖ = ‖γ t - γ 0‖)
    (V : ℕ → Set (ℝ × ℝ))
    (hcover : ∀ C ∈ A,
      ∀ p ∈ C, p ∈ rayPairs γ c → ∃ n, p ∈ V n)
    (hstep : ∀ n, CanOpen γ c H Good (V n)) :
    ∃ e : E ≃ₜ E, Clears γ c A e ∧
      ∀ p ∈ rayPairs γ c, (∀ s, Good s → p ∈ rayPairs (H s ∘ γ) c) →
        p ∈ rayPairs (e ∘ γ) c := by
  have hloc : IsLocallyClosed (punctured (-c) c 0) :=
    isClosed_Icc.isLocallyClosed.inter
      (isClosed_singleton (x := (0 : ℝ))).isOpen_compl.isLocallyClosed
  let : LocallyCompactSpace (Times c) := hloc.locallyCompactSpace
  let K := compactCovering (Times c)
  have hexh (t : Times c) : ∀ᶠ n in atTop, t ∈ K n := by
    obtain ⟨n,hn⟩ := exists_mem_compactCovering t
    exact (eventually_ge_atTop n).mono fun _ h => compactCovering_subset _ h hn
  have hz : 0 ∈ Icc (-c) c := ⟨neg_nonpos.mpr hb.le,hb.le⟩
  have hcont (s : S) : Continuous (view γ c (H s)) :=
    (continuousOn_angular ((H s).continuous.comp_continuousOn hc)
      ((H s).injective.comp_injOn hi) hz).domRestrict
  obtain ⟨s,e,f,hs,hrun,he,_,_,hf,hpairs⟩ :=
    Limits.infinite_composition_complete K (fun s => view γ c (H s)) H (fun _ => Good)
      (fun n _ z => Disjoint (rayPairs (H z ∘ γ) c) (V n))
      s₀ h₀ (isCompact_compactCovering _) hexh (fun _ s _ => hcont s)
      (fun _ => huc) hstep
  have hlim (t : ℝ) : Tendsto (fun n => H (s n) (γ t) - H (s n) (γ 0))
      atTop (𝓝 (e (γ t) - e (γ 0))) :=
    (he.tendsto_at (γ t)).sub (he.tendsto_at (γ 0))
  have hview (t : Times c) : f t = view γ c e t := by
    have hn : ‖e (γ t) - e (γ 0)‖ ≠ 0 :=
      (radius_pos (e.injective.comp_injOn hi) hz t.2).ne'
    exact tendsto_nhds_unique (hf.tendsto_at t) (((hlim t).norm.inv₀ hn).smul (hlim t))
  have before (p : ℝ × ℝ) (hp : p ∈ rayPairs (e ∘ γ) c) (n : ℕ) :
      p ∈ rayPairs (H (s n) ∘ γ) c := by
    let u : Times c := ⟨p.1,hp.1.1⟩
    let v : Times c := ⟨p.2,hp.1.2⟩
    have heq : f u = f v := (hview u).trans (Eq.trans hp.2.2 (hview v).symm)
    exact ⟨hp.1,hp.2.1,(hpairs u v).mp heq n⟩
  have sub : rayPairs (e ∘ γ) c ⊆ rayPairs γ c := by
    intro p hp
    have h := before p hp 0
    rw [hs,hid] at h
    exact h
  refine ⟨e,⟨?_,sub,?_⟩,?_⟩
  · intro t ht
    exact tendsto_nhds_unique (hlim t).norm
      (tendsto_const_nhds.congr fun n => (hrad _ (hrun n).1 _ ht).symm)
  · intro C hC
    rw [disjoint_left]
    intro p hp hpC
    obtain ⟨n,hn⟩ := hcover C hC p hpC (sub hp)
    exact disjoint_left.mp (hrun n).2 (before p hp (n+1)) hn
  · intro p hp hkeep
    let u : Times c := ⟨p.1,hp.1.1⟩
    let v : Times c := ⟨p.2,hp.1.2⟩
    have heq : f u = f v := (hpairs u v).mpr fun n => (hkeep _ (hrun n).1).2.2
    exact ⟨hp.1,hp.2.1,(hview u).symm.trans (heq.trans (hview v))⟩

theorem opens_of_steps (hb : c ∈ Ioc 0 B)
    (hc : ContinuousOn γ (Icc (-c) c)) (hi : InjOn γ (Icc (-c) c))
    (H : S → E ≃ₜ E) (Good : S → Prop) (s₀ : S)
    (h₀ : Good s₀) (hid : H s₀ = Homeomorph.refl E)
    (huc : ∀ s, Good s → UniformContinuous (H s).symm)
    (hrad : ∀ s, Good s → ∀ t ∈ Icc (-c) c, ‖H s (γ t) - H s (γ 0)‖ = ‖γ t - γ 0‖)
    (V : ℕ → Set (ℝ × ℝ))
    (hcover : ∀ C ∈ compacts γ B ∪ reversedFolds γ B,
      ∀ p ∈ C, p ∈ rayPairs γ c → ∃ n, p ∈ V n)
    (hstep : ∀ n, CanOpen γ c H Good (V n)) :
    Opens γ B := by
  obtain ⟨e,h,_⟩ := realize_steps _ hb.1 hc hi H Good s₀ h₀ hid huc hrad V hcover hstep
  exact ⟨c,hb,e.toOpenPartialHomeomorph,fun _ _ => mem_univ _,h.radius,h.subset,h.avoids⟩

open Quadrisecants.Matching Quadrisecants.EndsOfPairs

/-- Enough to give a finite move on each patch of any relative open
cover of the compact components, and on each reversed fold. -/
theorem flat_of_patches [Nontrivial E] (hb : c ∈ Ioc 0 B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : TwoVisits γ B)
    (H : S → E ≃ₜ E) (Good : S → Prop) (s₀ : S)
    (h₀ : Good s₀) (hid : H s₀ = Homeomorph.refl E)
    (huc : ∀ s, Good s → UniformContinuous (H s).symm)
    (hrad : ∀ s, Good s → ∀ t ∈ Icc (-c) c, ‖H s (γ t) - H s (γ 0)‖ = ‖γ t - γ 0‖)
    (hcompact : ∀ C ∈ compacts γ B, ∃ U : Set (ℝ × ℝ), C ⊆ U ∧
      IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U) ∧ CanOpen γ c H Good U)
    (hfold : ∀ C ∈ reversedFolds γ B, CanOpen γ c H Good C) :
    Wild.FlatAt (γ '' Icc (-B) B) (γ 0) := by
  let F := {U : Set (ℝ × ℝ) |
    IsOpen ((Subtype.val : pairs (look γ) (domain B) → ℝ × ℝ) ⁻¹' U) ∧ CanOpen γ c H Good U}
  have cov : ∀ C ∈ compacts γ B, ∃ U ∈ F, C ⊆ U := by
    intro C h
    obtain ⟨U,hU,h₁,h₂⟩ := hcompact C h
    exact ⟨U,⟨h₁,h₂⟩,hU⟩
  obtain ⟨V,hV,hcv⟩ := Schedule.schedule (F := F) (fun _ h => h.1) cov
    (FoldCover.reversedFolds_countable htwo)
  have sub : Icc (-c) c ⊆ Icc (-B) B := Icc_subset_Icc (neg_le_neg hb.2) hb.2
  apply flat_of_opens (hb.1.trans_le hb.2) hc hi htwo
  refine opens_of_steps hb (hc.mono sub) (hi.mono sub) H Good s₀ h₀ hid huc hrad V
    (fun C h p hp _ => hcv C h p hp) ?_
  intro n
  rcases hV n with h|h|h
  · exact h.2
  · exact hfold _ h
  · rw [h]
    exact canOpen_empty _ _ _ _

end Quadrisecants.Pipeline
