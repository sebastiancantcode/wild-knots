import Quadrisecants.Wild
import Quadrisecants.Turns

/-!
# Recognizing the germ of a diameter

An ambient chart that takes two branches to opposite points of each
small sphere takes their union to a line, including the converse
inclusion in the definition of local flatness.
-/

namespace Quadrisecants.Diameter

open Set Metric AffineSubspace Filter
open scoped Topology
open Quadrisecants.Wild

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_iff {w y : E} :
    y ∈ line[ℝ, (0:E), w] ↔ ∃ t : ℝ, t • w = y := by
  simp only [mem_affineSpan_pair_iff_exists_lineMap_eq,
    AffineMap.lineMap_apply_module, smul_zero, zero_add]

lemma poles {w y : E} (hw : ‖w‖ = 1) :
    y ∈ line[ℝ, (0:E), w] ↔ y = ‖y‖ • w ∨ y = ‖y‖ • (-w) := by
  rw [line_iff]
  constructor
  · rintro ⟨t,rfl⟩
    rw [norm_smul,hw,mul_one,Real.norm_eq_abs]
    rcases le_total 0 t with ht | ht
    · exact .inl (by rw [abs_of_nonneg ht])
    · exact .inr (by rw [abs_of_nonpos ht, neg_smul, smul_neg, neg_neg])
  · rintro (h|h)
    · exact ⟨_,h.symm⟩
    · exact ⟨-‖y‖,by rw [neg_smul, ← smul_neg, ← h]⟩

lemma size {t : ℝ} (ht : 0 ≤ t) {u : E} (hu : ‖u‖ = 1) :
    ‖t • u‖ = t := by rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg ht]

/-- A set that meets each small positive sphere at exactly two given points. -/
def TwoBranches (K : Set E) (a b : ℝ → E) (B : ℝ) : Prop :=
  0 ∈ K ∧ ∀ x : E, 0 < ‖x‖ → ‖x‖ < B →
    (x ∈ K ↔ x = ‖x‖ • a ‖x‖ ∨ x = ‖x‖ • b ‖x‖)

theorem flat_of_poles {K : Set E} {a b : ℝ → E} {B : ℝ} (hB : 0 < B)
    (hK : TwoBranches K a b B)
    (ha : ∀ t ∈ Ioc 0 B, ‖a t‖ = 1) (hb : ∀ t ∈ Ioc 0 B, ‖b t‖ = 1)
    (e : OpenPartialHomeomorph E E) (hs : e.source = ball 0 B)
    (hz : e 0 = 0) (hn : ∀ x ∈ e.source, ‖e x‖ = ‖x‖)
    {w : E} (hw : ‖w‖ = 1)
    (hp : ∀ t ∈ Ioo 0 B, e (t • a t) = t • w ∧ e (t • b t) = t • (-w)) :
    FlatAt K 0 := by
  have he : (0:E) ∈ e.source := hs.symm ▸ mem_ball_self hB
  have hnw : (0:E) ≠ w := by intro hh; simp [← hh] at hw
  refine ⟨e,0,w,he,hnw,?_⟩
  filter_upwards [e.open_source.mem_nhds he] with x hx
  by_cases hxz : x = 0
  · subst x
    rw [hz]
    exact iff_of_true hK.1 (left_mem_affineSpan_pair _ _ _)
  have hx' : ‖x‖ < B := by simpa [hs,mem_ball,dist_zero_right] using hx
  have hpos := norm_pos_iff.mpr hxz
  have ht : ‖x‖ ∈ Ioc 0 B := ⟨hpos,hx'.le⟩
  have hu (v : E) (hv : ‖v‖ = 1) : ‖x‖ • v ∈ e.source := by
    rw [hs,mem_ball,dist_zero_right,size hpos.le hv]
    exact hx'
  obtain ⟨h₁,h₂⟩ := hp ‖x‖ ⟨hpos,hx'⟩
  rw [hK.2 x hpos hx',poles hw,hn x hx,← h₁,← h₂]
  exact or_congr ⟨congrArg e, e.injOn hx (hu _ (ha _ ht))⟩
    ⟨congrArg e, e.injOn hx (hu _ (hb _ ht))⟩

variable {γ : ℝ → E} {B : ℝ}

noncomputable def posDir (γ : ℝ → E) (t : ℝ) := t⁻¹ • γ t
noncomputable def negDir (γ : ℝ → E) (t : ℝ) := t⁻¹ • γ (-t)

lemma radial_branches (hB : 0 < B)
    (h : ∀ t ∈ Icc (-B) B, ‖γ t‖ = |t|) :
    TwoBranches (γ '' Icc (-B) B) (posDir γ) (negDir γ) B := by
  constructor
  · have h₀ : 0 ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
    exact ⟨0,h₀,norm_eq_zero.mp ((h _ h₀).trans (abs_zero))⟩
  intro x hx hb
  rw [posDir,negDir,smul_inv_smul₀ hx.ne',smul_inv_smul₀ hx.ne']
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases (abs_eq (norm_nonneg _)).mp (h t ht).symm with he | he
    · exact .inl (congrArg γ he)
    · exact .inr (congrArg γ he)
  · rintro (he|he)
    · exact ⟨‖x‖,⟨by linarith,hb.le⟩,he.symm⟩
    · exact ⟨-‖x‖,⟨by linarith,by linarith⟩,he.symm⟩

theorem directions (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B))
    (hi : InjOn γ (Icc (-B) B)) (h : ∀ t ∈ Icc (-B) B, ‖γ t‖ = |t|) :
    ContinuousOn (posDir γ) (Ioc 0 B) ∧ ContinuousOn (negDir γ) (Ioc 0 B) ∧
    ∀ t ∈ Ioc 0 B, ‖posDir γ t‖ = 1 ∧ ‖negDir γ t‖ = 1 ∧ posDir γ t ≠ negDir γ t := by
  have hp : Ioc 0 B ⊆ Icc (-B) B := fun _ ht =>
    ⟨(neg_nonpos.mpr hB.le).trans ht.1.le,ht.2⟩
  have hm : MapsTo (fun t => -t) (Ioc 0 B) (Icc (-B) B) :=
    fun _ ht => ⟨neg_le_neg ht.2,(neg_nonpos.mpr ht.1.le).trans hB.le⟩
  have inv : ContinuousOn (fun t : ℝ => t⁻¹) (Ioc 0 B) :=
    continuousOn_id.inv₀ (fun _ ht => ht.1.ne')
  refine ⟨inv.smul (hc.mono hp),inv.smul (hc.comp continuous_neg.continuousOn hm),?_⟩
  intro t ht
  have ht' := ht.1.ne'
  unfold posDir negDir
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul,h _ (hp ht),Real.norm_eq_abs,abs_inv,inv_mul_cancel₀ (abs_ne_zero.mpr ht')]
  · rw [norm_smul,h _ (hm ht),Real.norm_eq_abs,abs_neg,abs_inv,inv_mul_cancel₀ (abs_ne_zero.mpr ht')]
  · intro he
    have he' := congrArg (t • ·) he
    simp only [smul_inv_smul₀ ht'] at he'
    have heq : t = -t := hi (hp ht) (hm ht) he'
    linarith [ht.1]

end Quadrisecants.Diameter

