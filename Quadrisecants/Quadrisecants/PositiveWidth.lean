import Quadrisecants.OpeningData

/-!
# A positive width preserving compact data away from the contacts

The denominator of the clipped quotient has a positive minimum on every
nonempty compact set avoiding the contacts. Raising the width to this
minimum leaves the denominator unchanged there.
-/

namespace Quadrisecants.PositiveWidth

open Set Realize OpeningData

theorem regularize {ε : ℝ} (P : Profile ε) (K : Set (Coord × Coord))
    (hk : IsCompact K) (hoff : ∀ p ∈ K, 0 < P.δ p.1 ∨ (p.2 : ℝ) ≠ 0) :
    ∃ Q : Profile ε, (∀ x, 0 < Q.δ x) ∧ ∀ p ∈ K, ∀ σ : ℝ,
      Opening.value (Q.a p.1) (Q.δ p.1) 0 (p.2 : ℝ) =
        Opening.value (P.a p.1) (P.δ p.1) σ (p.2 : ℝ) := by
  let d (p : Coord × Coord) := max (P.δ p.1) |(p.2 : ℝ)|
  have hd : Continuous d :=
    (P.continuous_δ.comp continuous_fst).sup continuous_snd.subtype_val.abs
  have hp (p) (h : p ∈ K) : 0 < d p :=
    lt_max_iff.mpr ((hoff p h).imp_right abs_pos.mpr)
  have lower : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ p ∈ K, κ ≤ d p := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1,zero_lt_one,le_rfl,fun _ h => h.elim⟩
    obtain ⟨p,h,hmin⟩ := hk.exists_isMinOn hne hd.continuousOn
    exact ⟨d p,hp p h,max_le (P.width p.1).2 (abs_le.mpr p.2.property),
      fun _ hq => hmin hq⟩
  obtain ⟨κ,hκ,hκ1,hle⟩ := lower
  let Q : Profile ε := { P with
    δ := fun x => max κ (P.δ x)
    continuous_δ := continuous_const.sup P.continuous_δ
    width := fun x => ⟨hκ.le.trans (le_max_left _ _),max_le hκ1 (P.width x).2⟩ }
  have hq (x) : 0 < Q.δ x := hκ.trans_le (le_max_left _ _)
  refine ⟨Q,hq,?_⟩
  intro p h σ
  have he : max (Q.δ p.1) |(p.2 : ℝ)| = d p :=
    (max_assoc κ (P.δ p.1) _).trans (max_eq_right (hle p h))
  rw [Opening.value,Opening.value,
    Opening.clip_eq_div ((hq p.1).trans_le (le_max_left _ _)),
    Opening.clip_eq_div (hp p h),he]

end Quadrisecants.PositiveWidth
