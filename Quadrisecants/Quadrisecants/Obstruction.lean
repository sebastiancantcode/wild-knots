import Quadrisecants.OrderCriterion
import Quadrisecants.Fold

/-!
# Finite witnesses at every scale

If an embedded arc fails to be locally flat at its centre, then one
branch visits some ray in the wrong radial order or two cross-branch
pairs require incompatible radial orders. If the arc has no four
collinear points, the latter pairs interleave strictly and lie on
different supporting lines.
-/

namespace Quadrisecants.Obstruction

open Set Filter
open scoped Topology
open Quadrisecants.Branches Quadrisecants.Angular Quadrisecants.Wild
open Quadrisecants.Matching

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

/-- Label each ordered pair by the branch containing the inner hit. -/
def leftInner (γ : ℝ → E) (p : ℝ × ℝ) : Prop :=
  ‖γ p.1 - γ 0‖ < ‖γ p.2 - γ 0‖

def rightInner (γ : ℝ → E) (p : ℝ × ℝ) : Prop :=
  ‖γ p.2 - γ 0‖ < ‖γ p.1 - γ 0‖

def invPair (γ : ℝ → E) (p : ℝ × ℝ) : Prop :=
  (p.2 < 0 ∧ leftInner γ p) ∨ (0 < p.1 ∧ rightInner γ p)

def linked (γ : ℝ → E) (p q : ℝ × ℝ) : Prop :=
  leftInner γ p ∧ rightInner γ q ∧
    p.1 ≤ q.1 ∧ q.1 < 0 ∧ 0 < p.2 ∧ p.2 ≤ q.2

noncomputable def rayPairs (γ : ℝ → E) (B : ℝ) : Set (ℝ × ℝ) :=
  pairs (angular γ (γ 0)) (punctured (-B) B 0)

theorem witness_inv
    (h : ¬Outward (fun t => γ t - γ 0) B) :
    ∃ p ∈ rayPairs γ B, invPair γ p := by
  by_contra hn
  apply h
  intro s hs t ht hi
  have ne : s ≠ t := by rintro rfl; exact hi.2.1.false
  constructor
  · intro ps pt
    apply lt_of_not_ge
    intro hle
    apply hn
    exact ⟨(t,s),⟨⟨⟨ht,pt.ne'⟩,⟨hs,ps.ne'⟩⟩,hle.lt_of_ne ne.symm,hi.2.2.symm⟩,
      .inr ⟨pt,hi.2.1⟩⟩
  · intro ns nt
    apply lt_of_not_ge
    intro hle
    apply hn
    exact ⟨(s,t),⟨⟨⟨hs,ns.ne⟩,⟨ht,nt.ne⟩⟩,hle.lt_of_ne ne,hi.2.2⟩,
      .inl ⟨nt,hi.2.1⟩⟩

theorem witness_link
    (h : Conflict (fun t => γ t - γ 0) B) :
    ∃ p ∈ rayPairs γ B, ∃ q ∈ rayPairs γ B, linked γ p q := by
  obtain ⟨a,b,c,d,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := h
  have ha : a ∈ punctured (-B) B 0 := ⟨⟨h₁,by linarith⟩,(h₂.trans_lt h₃).ne⟩
  have hb : b ∈ punctured (-B) B 0 := ⟨⟨h₁.trans h₂,by linarith⟩,h₃.ne⟩
  have hc : c ∈ punctured (-B) B 0 := ⟨⟨by linarith,h₅.trans h₆⟩,h₄.ne'⟩
  have hd : d ∈ punctured (-B) B 0 := ⟨⟨by linarith,h₆⟩,(h₄.trans_le h₅).ne'⟩
  exact ⟨(a,c),⟨⟨ha,hc⟩,by change a < c; linarith,h₇.2.2⟩,
    (b,d),⟨⟨hb,hd⟩,by change b < d; linarith,h₈.2.2.symm⟩,
    h₇.2.1,h₈.2.1,h₂,h₃,h₄,h₅⟩

theorem strict_link {p q : ℝ × ℝ} (hB : 0 < B)
    (hi : InjOn γ (Icc (-B) B)) (hk : Local.marked (γ '' Icc (-B) B) = ∅)
    (hp : p ∈ rayPairs γ B) (hq : q ∈ rayPairs γ B) (hl : linked γ p q) :
    p.1 < q.1 ∧ q.2 > p.2 ∧
    angular γ (γ 0) q.1 ≠ angular γ (γ 0) p.1 ∧
    angular γ (γ 0) q.1 ≠ -angular γ (γ 0) p.1 := by
  have hz : 0 ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
  have htwo := fiber_encard_le_two hi hz hk
  have hpq : p ≠ q := by
    rintro rfl
    exact lt_asymm hl.1 hl.2.1
  have pi := pair_projections htwo (Subset.refl (pairs (angular γ (γ 0)) (punctured (-B) B 0)))
  exact ⟨hl.2.2.1.lt_of_ne (pi.1.ne hp hq hpq),
    hl.2.2.2.2.2.lt_of_ne (pi.2.1.ne hp hq hpq),
    fun he => hpq (unique_pair htwo hp hq he.symm),
    no_opposite hi hz hk hp.1.1 hp.1.2 hp.2.1.ne hp.2.2 hq.1.1⟩

omit [InnerProductSpace ℝ E] in
theorem restrict_germ {b : ℝ} (hb : 0 < b) (hle : b ≤ B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B)) :
    (γ '' Icc (-b) b) =ᶠ[𝓝 (γ 0)] (γ '' Icc (-B) B) := by
  let A := Icc (-B) B ∩ (Ioo (-b) b)ᶜ
  have hB := (hb.trans_le hle).le
  have ka : IsCompact A := isCompact_Icc.inter_right isOpen_Ioo.isClosed_compl
  have hv : (γ '' A)ᶜ ∈ 𝓝 (γ 0) := by
    apply (ka.image_of_continuousOn (hc.mono inter_subset_left)).isClosed.isOpen_compl.mem_nhds
    rintro ⟨x,hx,he⟩
    have ex : x = 0 := hi hx.1 ⟨neg_nonpos.mpr hB,hB⟩ he
    exact hx.2 (ex.symm ▸ (show 0 ∈ Ioo (-b) b from ⟨neg_lt_zero.mpr hb,hb⟩))
  filter_upwards [hv] with x hx
  constructor
  · exact fun hx => image_mono (Icc_subset_Icc (neg_le_neg hle) hle) hx
  · rintro ⟨t,ht,rfl⟩
    have hu : t ∈ Ioo (-b) b := by
      by_contra hn
      exact hx ⟨t,⟨ht,hn⟩,rfl⟩
    exact mem_image_of_mem _ (Ioo_subset_Icc_self hu)

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem small_witness
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0)) {b : ℝ} (hb : 0 < b) (hle : b ≤ B) :
    (∃ p ∈ rayPairs γ b, invPair γ p) ∨
    (∃ p ∈ rayPairs γ b, ∃ q ∈ rayPairs γ b, linked γ p q) := by
  have hs : Icc (-b) b ⊆ Icc (-B) B := Icc_subset_Icc (neg_le_neg hle) hle
  exact (wild_order hb (hc.mono hs) (hi.mono hs)
    (fun h => hw ((flatAt_congr (restrict_germ hb hle hc hi)).mp h))).imp
    witness_inv witness_link

end Quadrisecants.Obstruction

