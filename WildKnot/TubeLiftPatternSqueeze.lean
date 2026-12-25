module

public import WildKnot.TubeLiftPatternBand

@[expose] public section

/-!
# The outer collar of a closed layer

A radial isotopy moves the boundary from radius 1 to radius 7/8,
fixing all radii up to 3/4. In particular the child is fixed pointwise.
-/

namespace WildKnot.TubeLift.Collar
open Framing Topology Set unitInterval
noncomputable section

def multiplier (t : I) (r : ℝ) := 1 - t.val * max 0 (r - 3/4) / 2

theorem mult_small (t : I) {r : ℝ} (h : r ≤ 3/4) : multiplier t r = 1 := by
  simp [multiplier,max_eq_left (sub_nonpos.mpr h)]

theorem mult_range (t : I) {r : ℝ} (h : r ≤ 1) :
    0 < multiplier t r ∧ multiplier t r ≤ 1 := by
  have hp := le_max_left (0:ℝ) (r-3/4)
  have hu : max 0 (r-3/4) ≤ 1/4 := max_le (by norm_num) (by linarith)
  unfold multiplier
  constructor
  · linarith [mul_le_of_le_one_left hp t.property.2]
  · linarith [mul_nonneg t.property.1 hp]

def squeeze : C(I × Solid,Solid) where
  toFun p := (p.2.1,⟨multiplier p.1 ‖p.2.2.val‖ • p.2.2.val,by
    have h := mult_range p.1 (Standard.norm_le p.2.2)
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg h.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) h.2).trans (Standard.norm_le _)⟩)
  continuous_toFun := by unfold multiplier; fun_prop

theorem squeeze_norm (t : I) (p : Solid) :
    ‖(squeeze (t,p)).2.val‖ = multiplier t ‖p.2.val‖ * ‖p.2.val‖ := by
  change ‖multiplier t ‖p.2.val‖ • p.2.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg (mult_range t (Standard.norm_le _)).1.le]

theorem squeeze_inside (t : I) (p : Solid) (h : ‖p.2.val‖ < 1) :
    ‖(squeeze (t,p)).2.val‖ < 1 := by
  rw [squeeze_norm]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (mult_range t h.le).2) h

theorem squeeze_zero (p : Solid) : squeeze (0,p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [squeeze,multiplier]

theorem squeeze_one (p : Solid) : ‖(squeeze (1,p)).2.val‖ < 1 := by
  rcases (Standard.norm_le p.2).eq_or_lt with h|h
  · rw [squeeze_norm,h]
    norm_num [multiplier]
  exact squeeze_inside _ _ h

theorem squeeze_mid (x : Boundary) : squeeze (1,x.val) = middle x := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change multiplier 1 ‖x.val.2.val‖ • x.val.2.val = (7/8:ℝ) • x.val.2.val
  rw [x.property]
  norm_num [multiplier]

theorem squeeze_small (t : I) (p : Solid) (h : ‖p.2.val‖ ≤ 3/4) : squeeze (t,p) = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [squeeze,mult_small t h]

theorem increases (t : I) {x y : ℝ} (hy : y ≤ 1) (h : x < y) :
    multiplier t x * x < multiplier t y * y := by
  have ht := t.property.2
  by_cases h' : y ≤ 3/4
  · simpa [mult_small t h',mult_small t (h.le.trans h')]
  have hh : 3/4 < y := lt_of_not_ge h'
  have ha : t.val * (y - 3/4) ≤ y - 3/4 := mul_le_of_le_one_left (by linarith) ht
  have hb : t.val * (y - 3/4) * y ≤ y - 3/4 :=
    (mul_le_of_le_one_right (mul_nonneg t.property.1 (by linarith)) hy).trans ha
  by_cases h'' : x ≤ 3/4
  · rw [mult_small t h'',multiplier,max_eq_right (sub_nonneg.mpr hh.le)]
    linarith
  have hu : t.val * (y + x - 3/4) < 2 := by
    apply lt_of_le_of_lt (mul_le_of_le_one_left (by linarith) ht)
    linarith
  rw [multiplier,multiplier,max_eq_right (by linarith : 0 ≤ x - 3/4),
    max_eq_right (sub_nonneg.mpr hh.le)]
  linarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hu)]

theorem squeeze_injective (t : I) : Function.Injective (fun p => squeeze (t,p)) := by
  intro p q h
  have hn := congrArg (fun v : Solid => ‖v.2.val‖) h
  change ‖(squeeze (t,p)).2.val‖ = ‖(squeeze (t,q)).2.val‖ at hn
  rw [squeeze_norm,squeeze_norm] at hn
  have he : ‖p.2.val‖ = ‖q.2.val‖ := by
    rcases lt_trichotomy ‖p.2.val‖ ‖q.2.val‖ with a|a|a
    · exact ((increases t (Standard.norm_le _) a).ne hn).elim
    · exact a
    · exact ((increases t (Standard.norm_le _) a).ne hn.symm).elim
  refine Prod.ext (show (squeeze (t,p)).1 = (squeeze (t,q)).1 from congrArg Prod.fst h) (Subtype.ext ?_)
  have hs : multiplier t ‖p.2.val‖ • p.2.val = multiplier t ‖q.2.val‖ • q.2.val :=
    congrArg (fun v : Solid => v.2.val) h
  rw [he] at hs
  exact smul_right_injective ℂ (mult_range t (Standard.norm_le _)).1.ne' hs

variable {s : Stage} {U V : Set (ℂ × ℝ)}

def press (h : U ⊆ range s.chart) : C(I × ↥U,ℂ × ℝ) :=
  s.chart.comp (squeeze.comp
    ⟨fun p => (p.1,unpack s h p.2),continuous_fst.prodMk ((unpack s h).continuous.comp continuous_snd)⟩)

theorem press_chart (h : U ⊆ range s.chart) (t : I) (x : U) (v : Solid)
    (he : x.val = s.chart v) : press h (t,x) = s.chart (squeeze (t,v)) := by
  have hv : unpack s h x = v := s.emb.injective ((chart_unpack _ _ _).trans he)
  change s.chart (squeeze (t, unpack s h x)) = _
  rw [hv]

theorem press_zero (h : U ⊆ range s.chart) (x : U) : press h (0,x) = x.val := by
  change s.chart (squeeze (0, unpack s h x)) = _
  rw [squeeze_zero,chart_unpack]

theorem press_avoids (h : U ⊆ range s.chart) (hV : V ⊆ closedCore s)
    (t : I) (x : U) (hx : x.val ∉ V) : press h (t,x) ∉ V := by
  intro ha
  obtain ⟨v,hv,he⟩ := hV ha
  have hb : v = squeeze (t,unpack s h x) := s.emb.injective he
  have hc : v = unpack s h x := squeeze_injective t ((squeeze_small t v hv).trans hb)
  apply hx
  rwa [← he,hc,chart_unpack] at ha

theorem press_injective (h : U ⊆ range s.chart) (t : I) :
    Function.Injective fun x => press h (t,x) := by
  intro x y he
  have hxy : unpack s h x = unpack s h y := squeeze_injective t (s.emb.injective he)
  exact Subtype.ext ((chart_unpack s h x).symm.trans ((congrArg s.chart hxy).trans (chart_unpack s h y)))

end
end WildKnot.TubeLift.Collar
