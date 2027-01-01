import Quadrisecants.Memory
import Quadrisecants.UnitAction
import Quadrisecants.PositiveWidth

/-!
# Extending the effect of one splitting on compact sets of directions

On a compact set away from the split values, put a small positive
floor under the width of the opening. This leaves the clipped quotient
unchanged there. Realizing the new profile on the unit sphere gives
a homeomorphism that can transport an entire subsequent chart.
-/
namespace Quadrisecants.Agreement

open Set Realize OpeningData Ambient Patch Columns Angular Families Windows EndsOfPairs

variable {E T : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace T]
variable {φ : Coord → Coord → E} {R ε η : ℝ} {p : Paths T R} {e : E ≃ₜ E}
variable {hη : 0 < η} {hη' : η < 1/2}

theorem on_directions (hφ : Cone.Chart φ) (he : Action φ (p.track hη hη').data ε e)
    (K : Set E) (hk : IsCompact K) (hn : ∀ v ∈ K, ‖v‖ = 1)
    (hoff : ∀ x : Coord, ((x : ℝ),0) ∈ p.P → φ x Sided.zero ∉ K) :
    ∃ H : E ≃ₜ E, (∀ v, ‖H v‖ = ‖v‖) ∧ ∀ v, direction v ∈ K → Covered φ p v →
      H (direction v) = direction (e v) := by
  let M := Function.uncurry φ ⁻¹' K
  have hm : IsCompact M := (hk.isClosed.preimage hφ.continuous).isCompact
  let P := (p.track hη hη').profile
  have hu : ∀ q ∈ M, 0 < P.δ q.1 ∨ (q.2 : ℝ) ≠ 0 := by
    rintro ⟨x,y⟩ h
    apply or_iff_not_imp_right.mpr
    intro hy
    have hy' : y = Sided.zero := Subtype.ext (not_not.mp hy)
    change φ x y ∈ K at h
    rw [hy'] at h
    apply lt_of_le_of_ne (P.width x).1
    intro eq
    exact hoff x ((width_eq_zero_iff hη hη' p.compact p.nonempty x).mp eq.symm) h
  obtain ⟨Q,hQ,hq⟩ := PositiveWidth.regularize P M hm hu
  obtain ⟨H,hnorm,hfix,ha⟩ := UnitAction.extend hφ Q (by linarith) hQ
  refine ⟨H,hnorm,fun v hv h => ?_⟩
  rcases h with ⟨i,hi⟩|h
  · rw [represented hφ hi] at hv ⊢
    rw [moved hφ he hi]
    apply ha
    exact (hq (p.x i,p.y i) hv (p.label i)).symm
  · rw [outside hφ he h]
    exact hfix _ (hn _ hv) h.2

variable {γ : ℝ → E} {c : ℝ} {V : Set (ℝ × ℝ)}

/-- A compact collection of uncut visits misses every active value,
even when some of those visits have unsplit partners. -/
theorem avoid_axis (W : Window (look γ) V) (hf : W.mask = Mask.full)
    (htwo : AtMostTwo γ c) (hv : V ⊆ Obstruction.rayPairs γ c)
    {K : Set ℝ} (hs : K ⊆ punctured (-c) c 0) (hd : Disjoint K (used V))
    (x : Coord) (hx : ((x : ℝ),0) ∈ W.layout.P) :
    W.φ x Sided.zero ∉ look γ '' K := by
  rintro ⟨t,ht,eq⟩
  have active : W.layout.active (look γ t) := by
    have : 0 < W.mask.val x := by rw [hf]; exact zero_lt_one
    exact ⟨x,hx,this,eq⟩
  obtain ⟨q,hq,e⟩ := (W.active_iff _).mp active
  apply disjoint_left.mp hd ht
  rcases full_fiber htwo (hv hq) (hs ht) e with h|h
  · exact .inl ⟨q,hq,h.symm⟩
  · exact .inr ⟨q,hq,h.symm⟩

theorem on_times (W : Window (look γ) V) (hf : W.mask = Mask.full)
    (h0 : γ 0 = 0) (hz : 0 ∈ Icc (-c) c)
    (hc : ContinuousOn γ (Icc (-c) c)) (hi : InjOn γ (Icc (-c) c))
    (htwo : AtMostTwo γ c) (hv : V ⊆ Obstruction.rayPairs γ c)
    (he : Action W.φ (p.track hη hη').data ε e) (hP : p.P = W.layout.P)
    (hcov : ∀ t ∈ punctured (-c) c 0, Covered W.φ p (γ t)) :
    Matches (look γ) (look (e ∘ γ)) (punctured (-c) c 0) V := by
  intro K hs hk hd
  have hcmp : IsCompact (look γ '' K) :=
    hk.image_of_continuousOn ((continuousOn_angular hc hi hz).mono hs)
  have hn : ∀ v ∈ look γ '' K, ‖v‖ = 1 := by
    rintro _ ⟨t,ht,rfl⟩
    exact norm_angular hi hz (hs ht)
  obtain ⟨H,hH,h⟩ := on_directions W.chart he _ hcmp hn
    (fun x hx => avoid_axis W hf htwo hv hs hd x (hP ▸ hx))
  refine ⟨H,hH,fun t ht => ?_⟩
  have hz' : (e ∘ γ) 0 = 0 := (congrArg e h0).trans he.fixes_zero
  have hm := mem_image_of_mem (look γ) ht
  rw [look_eq h0] at hm ⊢
  rw [look_eq hz']
  exact h _ hm (hcov t (hs ht))

end Quadrisecants.Agreement
