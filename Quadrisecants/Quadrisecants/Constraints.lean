import Quadrisecants.Branches

/-!
# Closed inequalities for contacts on opposite branches

Use nonnegative times x and y on the two branches γ x and γ (-y).
Clearing the two norms in the angular equation gives closed subsets
of a compact square, even when no direction has a limit at the centre.
The extra axis points introduced this way impose only tautological bounds.
-/

namespace Quadrisecants.Branches

open Set
open Quadrisecants.Columns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

def weak (u v : E) : Prop := ‖u‖ ≤ ‖v‖ ∧ ‖v‖ • u = ‖u‖ • v

theorem weak_closed : IsClosed {p : E × E | weak p.1 p.2} :=
  (isClosed_le continuous_fst.norm continuous_snd.norm).inter
    (isClosed_eq (continuous_snd.norm.smul continuous_fst)
      (continuous_fst.norm.smul continuous_snd))

theorem Inner.weak_pair {s t : ℝ} (h : Inner γ s t) : weak (γ s) (γ t) := by
  obtain ⟨hx,hy,he⟩ := h
  obtain ⟨_,ex⟩ := direction_spec hx
  obtain ⟨_,ey⟩ := direction_spec (hx.trans hy)
  refine ⟨hy.le,?_⟩
  calc
    _ = ‖γ t‖ • (‖γ s‖ • direction (γ s)) := congrArg (‖γ t‖ • ·) ex.symm
    _ = ‖γ s‖ • (‖γ t‖ • direction (γ t)) := by rw [he, smul_comm]
    _ = _ := by rw [ey]

abbrev square (B : ℝ) := Icc (0:ℝ) B ×ˢ Icc (0:ℝ) B

def posInner (γ : ℝ → E) (B : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ square B | weak (γ p.1) (γ (-p.2))}

def negInner (γ : ℝ → E) (B : ℝ) : Set (ℝ × ℝ) :=
  {p ∈ square B | weak (γ (-p.2)) (γ p.1)}

theorem compact_constraints (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B)) :
    IsCompact (posInner γ B) ∧ IsCompact (negInner γ B) := by
  have ks : IsCompact (square B) := isCompact_Icc.prod isCompact_Icc
  have hp : ContinuousOn (fun p : ℝ × ℝ => γ p.1) (square B) :=
    hc.comp continuous_fst.continuousOn
      (fun _ h => ⟨(neg_nonpos.mpr hB.le).trans h.1.1,h.1.2⟩)
  have hn : ContinuousOn (fun p : ℝ × ℝ => γ (-p.2)) (square B) :=
    hc.comp continuous_snd.neg.continuousOn
      (fun _ h => ⟨neg_le_neg h.2.2,(neg_nonpos.mpr h.2.1).trans hB.le⟩)
  have kp : IsClosed (posInner γ B) :=
    (hp.prodMk hn).preimage_isClosed_of_isClosed ks.isClosed weak_closed
  have kn : IsClosed (negInner γ B) :=
    (hn.prodMk hp).preimage_isClosed_of_isClosed ks.isClosed weak_closed
  exact ⟨ks.of_isClosed_subset kp (fun _ h => h.1),ks.of_isClosed_subset kn (fun _ h => h.1)⟩

/-- If the first radius is positive, the cleared equation has introduced
no false contact. -/
theorem weak.inner {s t : ℝ} (h : weak (γ s) (γ t))
    (hi : InjOn γ (Icc (-B) B)) (h0 : γ 0 = 0)
    (hs : s ∈ Icc (-B) B) (ht : t ∈ Icc (-B) B)
    (hs0 : s ≠ 0) (hst : s ≠ t) : Inner γ s t := by
  have hz : (0:ℝ) ∈ Icc (-B) B := by constructor <;> linarith [hs.1,hs.2]
  have hp := norm_pos_iff.mpr ((hi.ne hs hz hs0).trans_eq h0)
  have ht' := hp.trans_le h.1
  refine ⟨hp,lt_of_le_of_ne h.1 ?_,?_⟩
  · intro he
    have hw := h.2
    rw [← he] at hw
    exact hi.ne hs ht hst ((smul_right_inj hp.ne').mp hw)
  · apply (smul_right_inj hp.ne').mp
    apply (smul_right_inj ht'.ne').mp
    rw [(direction_spec hp).2, smul_comm ‖γ t‖ ‖γ s‖,
      (direction_spec ht').2]
    exact h.2

/-- In arc order a ≤ b < 0 < c ≤ d the inner points are a and d.
Their partners are c and b, respectively. -/
def Conflict (γ : ℝ → E) (B : ℝ) : Prop :=
  ∃ a b c d : ℝ, -B ≤ a ∧ a ≤ b ∧ b < 0 ∧ 0 < c ∧ c ≤ d ∧ d ≤ B ∧
    Inner γ a c ∧ Inner γ d b

theorem no_conflict (hB : 0 < B) (hi : InjOn γ (Icc (-B) B)) (h0 : γ 0 = 0)
    (h : ¬ Conflict γ B) :
    ∀ p ∈ posInner γ B, ∀ n ∈ negInner γ B, n.1 ≤ p.1 → p.2 ≤ n.2 →
      p = (0,0) ∧ n = (0,0) := by
  rintro ⟨d,x⟩ ⟨⟨hd,hx⟩,hp⟩ ⟨c,y⟩ ⟨⟨hc,hy⟩,hn⟩ hcd hxy
  change weak (γ d) (γ (-x)) at hp
  change weak (γ (-y)) (γ c) at hn
  change c ≤ d at hcd
  change x ≤ y at hxy
  have ip {t : ℝ} (ht : t ∈ Icc 0 B) : t ∈ Icc (-B) B :=
    ⟨(neg_nonpos.mpr hB.le).trans ht.1,ht.2⟩
  have im {t : ℝ} (ht : t ∈ Icc 0 B) : -t ∈ Icc (-B) B :=
    ⟨neg_le_neg ht.2,(neg_nonpos.mpr ht.1).trans hB.le⟩
  have hz := ip (left_mem_Icc.mpr hB.le)
  have zero {u v : ℝ} (hw : weak (γ u) (γ v)) (hu : u ∈ Icc (-B) B)
      (hv : v = 0) : u = 0 := by
    have hh := hw.1
    rw [hv,h0,norm_zero] at hh
    exact hi hu hz ((norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))).trans h0.symm)
  have hdx (he : x = 0) := zero hp (ip hd) (neg_eq_zero.mpr he)
  have hyc (he : c = 0) := neg_eq_zero.mp (zero hn (im hy) he)
  rcases hc.1.eq_or_lt with he|ht
  · have hy' := hyc he.symm
    have hx' := le_antisymm (hxy.trans hy'.le) hx.1
    simp [hx', hy', hdx hx']
    exact he.symm
  have hd' := ht.trans_le hcd
  have hx' : 0 < x := hx.1.lt_of_ne (fun he => hd'.ne' (hdx he.symm))
  have hy' := hx'.trans_le hxy
  apply False.elim
  apply h
  exact ⟨-y,-x,c,d,neg_le_neg hy.2,neg_le_neg hxy,neg_lt_zero.mpr hx',ht,hcd,hd.2,
    hn.inner hi h0 (im hy) (ip hc) (neg_ne_zero.mpr hy'.ne') (by linarith),
    hp.inner hi h0 (ip hd) (im hx) hd'.ne' (by linarith)⟩

end Quadrisecants.Branches

