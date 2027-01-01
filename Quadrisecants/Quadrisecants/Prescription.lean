import Quadrisecants.Height
import Quadrisecants.Regrade

/-!
# Prescribing the radius on an arc in the order along each ray

The polar cylinder keeps every direction over the center. The prescription
is a closed relation obtained by projecting out the compact arc parameter.
In particular its continuity does not require the arc to have a limiting
direction at the center.
-/

noncomputable section
namespace Quadrisecants.Prescription

open Set Metric Height
open Quadrisecants.Regrade (point norm_point continuous_point)

abbrev Cylinder (E : Type*) [NormedAddCommGroup E] (R : ℝ) :=
  Regrade.Cylinder E R

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {γ : ℝ → E} {B R : ℝ}

private lemma direction_point {p : Cylinder E R} (h : 0 < (p.2 : ℝ)) :
    ‖point p‖⁻¹ • point p = (p.1 : E) := by
  rw [norm_point, point, inv_smul_smul₀ h.ne']

/-- The bottom is already represented by the zero arc parameter.
The top is a separate component of the prescription. -/
private def Entry (γ : ℝ → E) (B : ℝ) (p : Cylinder E R) (u : Segment 0 R) : Prop :=
  (∃ t ∈ Icc (-B) B, point p = γ t ∧ (u : ℝ) = |t|) ∨
  ((p.2 : ℝ) = R ∧ (u : ℝ) = R)

private lemma closed_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {P : X → Y → Prop}
    (h : IsClosed {z : X × Y | P z.1 z.2}) : IsClosed {x | ∃ y, P x y} := by
  have he : {x | ∃ y, P x y} = Prod.fst '' {z : X × Y | P z.1 z.2} := by
    ext x
    simp
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ h

private lemma closed_entry (hc : ContinuousOn γ (Icc (-B) B)) :
    IsClosed {z : Cylinder E R × Segment 0 R | Entry γ B z.1 z.2} := by
  let Z := Cylinder E R × Segment 0 R
  let P := fun (z : Z) (t : Segment (-B) B) =>
    point z.1 = γ t ∧ (z.2 : ℝ) = |(t : ℝ)|
  have hp : Continuous (point (E := E) (R := R)) := continuous_point
  have hg : Continuous (fun t : Segment (-B) B => γ t) :=
    continuousOn_iff_continuous_domRestrict.mp hc
  have hp' : IsClosed {z : Z | ∃ t, P z t} := by
    apply closed_exists
    exact (isClosed_eq (hp.comp continuous_fst.fst) (hg.comp continuous_snd)).inter
      (isClosed_eq continuous_fst.snd.subtype_val continuous_snd.subtype_val.abs)
  have hu : IsClosed {z : Z | (z.1.2 : ℝ) = R ∧ (z.2 : ℝ) = R} :=
    (isClosed_eq continuous_fst.snd.subtype_val continuous_const).inter
      (isClosed_eq continuous_snd.subtype_val continuous_const)
  simpa only [P, Subtype.exists, exists_prop, Entry, Set.ofPred_or] using hp'.union hu

private lemma entry_unique (hi : InjOn γ (Icc (-B) B))
    (hn : ∀ t ∈ Icc (-B) B, ‖γ t‖ < R)
    {p : Cylinder E R} {u v : Segment 0 R} (hu : Entry γ B p u) (hv : Entry γ B p v) :
    u = v := by
  have nr {t : ℝ} (ht : t ∈ Icc (-B) B) (he : point p = γ t) : (p.2 : ℝ) ≠ R := by
    rw [← norm_point, he]
    exact (hn t ht).ne
  apply Subtype.ext
  rcases hu with ⟨s,hs,es,eu⟩ | ⟨hp,eu⟩ <;>
    rcases hv with ⟨t,ht,et,ev⟩ | ⟨hp',ev⟩
  · rw [eu, ev, hi hs ht (es.symm.trans et)]
  · exact (nr hs es hp').elim
  · exact (nr ht et hp).elim
  · exact eu.trans ev.symm

/-- The target radius |t| respects the old strict order on each ray.
Opposite rays impose no comparison. -/
def RadialOrder (γ : ℝ → E) (B : ℝ) : Prop :=
  ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B, 0 < ‖γ s‖ → ‖γ s‖ < ‖γ t‖ →
    ‖γ s‖⁻¹ • γ s = ‖γ t‖⁻¹ • γ t → |s| < |t|

lemma of_angular_inj (h0 : γ 0 = 0)
    (ha : InjOn (fun t => ‖γ t‖⁻¹ • γ t) (Icc (-B) B \ {0})) :
    RadialOrder γ B := by
  intro s hs t ht hpos hlt he
  have hs0 : s ≠ 0 := by rintro rfl; simp [h0] at hpos
  have ht0 : t ≠ 0 := by
    intro et
    have h := hpos.trans hlt
    simp [et,h0] at h
  exact False.elim (hlt.ne (congrArg (fun r => ‖γ r‖) (ha ⟨hs,hs0⟩ ⟨ht,ht0⟩ he)))

private lemma entry_strict (hB : 0 < B) (hBR : B < R)
    (hi : InjOn γ (Icc (-B) B)) (h0 : γ 0 = 0)
    (ha : RadialOrder γ B)
    {p q : Cylinder E R} {u v : Segment 0 R} (hu : Entry γ B p u) (hv : Entry γ B q v)
    (hpq : p.1 = q.1) (hr : p.2 < q.2) : u < v := by
  change (p.2 : ℝ) < (q.2 : ℝ) at hr
  change (u : ℝ) < (v : ℝ)
  rcases hu with ⟨s,hs,es,eu⟩ | ⟨hpr,_⟩
  · rw [eu]
    rcases hv with ⟨t,ht,et,ev⟩ | ⟨_,ev⟩
    · rw [ev]
      have hq := lt_of_le_of_lt p.2.property.1 hr
      have ht0 : t ≠ 0 := by
        intro he
        rw [← norm_point, et, he, h0, norm_zero] at hq
        exact hq.false
      rcases p.2.property.1.eq_or_lt with h | h
      · have he : s = 0 := by
          apply hi hs ⟨neg_nonpos.mpr hB.le,hB.le⟩
          rw [← es, point, ← h, zero_smul, h0]
        rw [he, abs_zero]
        exact abs_pos.mpr ht0
      · apply ha s hs t ht
        · rwa [← es, norm_point]
        · rwa [← es, ← et, norm_point, norm_point]
        · rw [← es, ← et, direction_point h, direction_point hq, hpq]
    · rw [ev]
      exact (abs_le.mpr hs).trans_lt hBR
  · exact ((hr.trans_le q.2.property.2).ne hpr).elim

/-- Change radii on the whole cylinder. Every polar representative of an
arc point acquires the desired radius, including every representative of zero. -/
theorem prescribe_ordered [FiniteDimensional ℝ E] (hB : 0 < B) (hBR : B < R)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) (hn : ∀ t ∈ Icc (-B) B, ‖γ t‖ < R)
    (ha : RadialOrder γ B) :
    ∃ H : Cylinder E R ≃ₜ Cylinder E R,
      (∀ p, (H p).1 = p.1) ∧
      (∀ p, (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = R → H p = p) ∧
      ∀ p, ∀ t ∈ Icc (-B) B, (p.2 : ℝ) • (p.1 : E) = γ t → ((H p).2 : ℝ) = |t| := by
  let := FiniteDimensional.proper ℝ E
  let : CompactSpace ↥(sphere (0 : E) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hR := (hB.trans hBR).le
  let D : Set (Cylinder E R) := {p | ∃ u, Entry γ B p u}
  have hD : IsClosed D := closed_exists (closed_entry hc)
  let g : D → Segment 0 R := fun p => p.property.choose
  have hg (p : D) : Entry γ B p.val (g p) := p.property.choose_spec
  have hgc : Continuous g := by
    apply continuous_of_isClosed_graph
    have he : Function.graph g =
        (fun z : D × Segment 0 R => (z.1.val,z.2)) ⁻¹'
          {z : Cylinder E R × Segment 0 R | Entry γ B z.1 z.2} := by
      ext ⟨p,u⟩
      change g p = u ↔ Entry γ B p.val u
      exact ⟨fun e => e ▸ hg p, entry_unique hi hn (hg p)⟩
    rw [he]
    exact (closed_entry hc).preimage (continuous_fst.subtype_val.prodMk continuous_snd)
  have hm : FiberwiseStrictMono g :=
    fun d e => entry_strict hB hBR hi h0 ha (hg d) (hg e)
  have hlo (x : sphere (0 : E) 1) : Entry γ B (x, lower hR) (lower hR) := by
    exact .inl ⟨0, ⟨neg_nonpos.mpr hB.le, hB.le⟩, by simp [point, lower, h0], abs_zero.symm⟩
  have hhi (x : sphere (0 : E) 1) : Entry γ B (x, upper hR) (upper hR) :=
    .inr ⟨rfl,rfl⟩
  obtain ⟨H,hfst,_,hdata⟩ := Height.height_extension hR hD hgc hm
    (fun x => ⟨_,hlo x⟩) (fun x => ⟨_,hhi x⟩)
    (fun x => entry_unique hi hn (hg _) (hlo x)) (fun x => entry_unique hi hn (hg _) (hhi x))
  have act (p : Cylinder E R) (u : Segment 0 R) (h : Entry γ B p u) : H p = (p.1,u) :=
    (hdata ⟨p, u, h⟩).trans (Prod.ext rfl (entry_unique hi hn (hg _) h))
  refine ⟨H,hfst,?_,?_⟩
  · rintro ⟨x,r⟩ (h | h)
    · have e : r = lower hR := Subtype.ext h
      subst r
      exact act _ _ (hlo x)
    · have e : r = upper hR := Subtype.ext h
      subst r
      exact act _ _ (hhi x)
  · intro p t ht he
    let u : Segment 0 R := ⟨|t|,abs_nonneg _, (abs_le.mpr ht).trans hBR.le⟩
    rw [act p u (.inl ⟨t,ht,he,rfl⟩)]

theorem prescribe_radius [FiniteDimensional ℝ E] (hB : 0 < B) (hBR : B < R)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) (hn : ∀ t ∈ Icc (-B) B, ‖γ t‖ < R)
    (ha : InjOn (fun t => ‖γ t‖⁻¹ • γ t) (Icc (-B) B \ {0})) :
    ∃ H : Cylinder E R ≃ₜ Cylinder E R,
      (∀ p, (H p).1 = p.1) ∧
      (∀ p, (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = R → H p = p) ∧
      ∀ p, ∀ t ∈ Icc (-B) B, (p.2 : ℝ) • (p.1 : E) = γ t → ((H p).2 : ℝ) = |t| := by
  exact prescribe_ordered hB hBR hc hi h0 hn (of_angular_inj h0 ha)

end Quadrisecants.Prescription
