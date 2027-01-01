import Quadrisecants.MatchArc

/-!
# Opening with control of every later compact chart

At this step a full mask opens every contact in the chosen window.
All future matching maps refer to the same actual opening.
-/
namespace Quadrisecants.Agreement
open Set Realize Ambient OpeningData Angular Patch Obstruction Families Windows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {c R ε : ℝ} {V : Set (ℝ × ℝ)}

theorem make_move (W : Window (look γ) V) (hf : W.mask = Mask.full)
    (h0 : γ 0 = 0) (hz : 0 ∈ Icc (-c) c)
    (hc : ContinuousOn γ (Icc (-c) c)) (hi : InjOn γ (Icc (-c) c))
    (htwo : AtMostTwo γ c) (hv : V ⊆ rayPairs γ c) (hε : 0 < ε) :
    ∃ g, Move γ c V ε g := by
  obtain ⟨M,hM⟩ := (isCompact_Icc.image_of_continuousOn hc.norm).bddAbove
  let R : ℝ := max M 0 + 1
  have hb (t) (ht : t ∈ Icc (-c) c) : ‖γ t‖ < R :=
    ((show ‖γ t‖ ≤ M from hM (mem_image_of_mem _ ht)).trans (le_max_left _ _)).trans_lt
      (lt_add_one _)
  have hR : 0 ≤ R := by unfold R; positivity
  let : CompactSpace (ChartTrack.T γ c W.φ R) := ChartTrack.compact_space W.chart hc R
  obtain ⟨d⟩ := ChartTrack.exists_data W.chart hc hi hb
  let p : Paths (ChartTrack.T γ c W.φ R) R := W.layout.paths d hi h0 (W.fits h0 htwo hv)
  obtain ⟨η,hη,hη',g,he,_⟩ := opening W.chart p hR hε
  have cov : ∀ t ∈ punctured (-c) c 0, Covered W.φ p (γ t) := d.covered hi h0 hb
  refine ⟨g,he.fixes_zero,he.norm,he.uc,he.move,he.angle,?_,
    on_times W hf h0 hz hc hi htwo hv he rfl cov⟩
  have iff (u v : ℝ) (hu : u ∈ punctured (-c) c 0) (hv' : v ∈ punctured (-c) c 0) :
      look (g ∘ γ) u = look (g ∘ γ) v ↔
      look γ u = look γ v ∧ ¬Split W.φ p (γ u) (γ v) := by
    simp only [look,angular,Function.comp_apply,h0,he.fixes_zero,sub_zero]
    exact direction_eq_iff W.chart he (cov u hu) (cov v hv')
  have split (q) (hq : q ∈ rayPairs γ c) :
      Split W.φ p (γ q.1) (γ q.2) ↔ q ∈ V :=
    (W.layout.split_iff d hi h0 (W.fits h0 htwo hv) hb hq).trans
      (W.cuts_iff h0 htwo hv hq)
  ext q
  constructor
  · intro h
    obtain ⟨e,hn⟩ := (iff _ _ h.1.1 h.1.2).mp h.2.2
    have hq : q ∈ rayPairs γ c := ⟨h.1,h.2.1,e⟩
    exact ⟨hq,fun h' => hn ((split q hq).mpr h')⟩
  · rintro ⟨hq,hn⟩
    exact ⟨hq.1,hq.2.1,(iff _ _ hq.1.1 hq.1.2).mpr
      ⟨hq.2.2,fun h' => hn ((split q hq).mp h')⟩⟩

end Quadrisecants.Agreement
