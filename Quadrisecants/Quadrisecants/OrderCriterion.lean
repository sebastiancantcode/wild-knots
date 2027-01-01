import Quadrisecants.Constraints
import Quadrisecants.Barrier

/-!
# A criterion for radial straightening

A new radius that increases outwards along both halves and preserves every
ray order exists exactly when neither an inversion on one branch nor two
incompatible cross-branch demands occur. These are finite obstructions
even though the angular projection can have infinitely many double points.
-/

namespace Quadrisecants.Branches

open Set
open Quadrisecants.Wild Quadrisecants.Columns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

def Feasible (γ : ℝ → E) (B : ℝ) : Prop :=
  ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ StrictMono θ ∧
    ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B, Inner γ s t → |θ s| < |θ t|

lemma Feasible.outward (hf : Feasible γ B) : Outward γ B := by
  obtain ⟨θ,_,ht,hm,h⟩ := hf
  intro s hs t ht' he
  have le := h s hs t ht' he
  constructor
  · intro a b
    rw [abs_of_pos (show 0 < θ s from ht ▸ hm a),
      abs_of_pos (show 0 < θ t from ht ▸ hm b)] at le
    exact hm.lt_iff_lt.mp le
  · intro a b
    rw [abs_of_neg (show θ s < 0 from ht ▸ hm a),
      abs_of_neg (show θ t < 0 from ht ▸ hm b), neg_lt_neg_iff] at le
    exact hm.lt_iff_lt.mp le

lemma Feasible.no_conflict (hf : Feasible γ B) : ¬ Conflict γ B := by
  obtain ⟨θ,_,ht,hm,h⟩ := hf
  rintro ⟨a,b,c,d,ha,hab,hb,hc,hcd,hd,h₁,h₂⟩
  have h₃ := h a ⟨ha,by linarith⟩ c ⟨by linarith,hcd.trans hd⟩ h₁
  have h₄ := h d ⟨by linarith,hd⟩ b ⟨ha.trans hab,by linarith⟩ h₂
  have n (x : ℝ) (hx : x < 0) : θ x < 0 := ht ▸ hm hx
  have p (x : ℝ) (hx : 0 < x) : 0 < θ x := ht ▸ hm hx
  rw [abs_of_neg (n _ (hab.trans_lt hb)),abs_of_pos (p _ hc)] at h₃
  rw [abs_of_neg (n _ hb),abs_of_pos (p _ (hc.trans_le hcd))] at h₄
  exact (not_lt_of_ge (neg_le_neg (hm.monotone hab)))
    ((h₃.trans_le (hm.monotone hcd)).trans h₄)

theorem feasible_of_order (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) (hout : Outward γ B) (hno : ¬ Conflict γ B) :
    Feasible γ B := by
  obtain ⟨kp,kn⟩ := compact_constraints hB hc
  have z : (0:ℝ) ∈ Icc 0 B := ⟨le_rfl,hB.le⟩
  have hp : (0,0) ∈ posInner γ B := ⟨⟨z,z⟩,by simp [weak]⟩
  have hn : (0,0) ∈ negInner γ B := ⟨⟨z,z⟩,by simp [weak]⟩
  obtain ⟨f,cf,mf,hf,k₁,k₂⟩ := Barrier.separate hB kp kn
    (fun _ h => h.1) (fun _ h => h.1) hp hn (no_conflict hB hi h0 hno)
  obtain ⟨θ,ct,ht,mt,ep,en⟩ := extend_positive hB cf mf hf
  refine ⟨θ,ct,ht,mt,?_⟩
  intro s hs t htm h
  have nz (x : ℝ) (h : 0 < ‖γ x‖) : x ≠ 0 := by
    rintro rfl
    simp [h0] at h
  obtain ⟨h₁,h₂⟩ := hout s hs t htm h
  have n (x : ℝ) (hx : x < 0) : θ x < 0 := ht ▸ mt hx
  have p (x : ℝ) (hx : 0 < x) : 0 < θ x := ht ▸ mt hx
  rcases (nz s h.1).lt_or_gt with hns|hps <;>
    rcases (nz t (h.1.trans h.2.1)).lt_or_gt with hnt|hpt
  · rw [abs_of_neg (n _ hns),abs_of_neg (n _ hnt)]
    exact neg_lt_neg (mt (h₂ hns hnt))
  · have it : t ∈ Icc 0 B := ⟨hpt.le,htm.2⟩
    have isx : -s ∈ Icc 0 B := ⟨neg_nonneg.mpr hns.le,by linarith [hs.1]⟩
    have hm : (t,-s) ∈ negInner γ B := ⟨⟨it,isx⟩,by simpa only [neg_neg] using h.weak_pair⟩
    rw [abs_of_neg (n _ hns),abs_of_pos (p _ hpt),ep t it,en s hns.le]
    exact k₂ _ hm (fun he => hpt.ne' (congrArg Prod.fst he))
  · have isx : s ∈ Icc 0 B := ⟨hps.le,hs.2⟩
    have it : -t ∈ Icc 0 B := ⟨neg_nonneg.mpr hnt.le,by linarith [htm.1]⟩
    have hm : (s,-t) ∈ posInner γ B := ⟨⟨isx,it⟩,by simpa only [neg_neg] using h.weak_pair⟩
    rw [abs_of_pos (p _ hps),abs_of_neg (n _ hnt),ep s isx,en t hnt.le]
    exact k₁ _ hm (fun he => hps.ne' (congrArg Prod.fst he))
  · rw [abs_of_pos (p _ hps),abs_of_pos (p _ hpt)]
    exact mt (h₁ hps hpt)

theorem feasible_iff (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) :
    Feasible γ B ↔ Outward γ B ∧ ¬ Conflict γ B :=
  ⟨fun h => ⟨h.outward,h.no_conflict⟩,fun h => feasible_of_order hB hc hi h0 h.1 h.2⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem flat_of_order (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) (hout : Outward γ B) (hno : ¬ Conflict γ B) :
    FlatAt (γ '' Icc (-B) B) 0 := by
  obtain ⟨θ,ct,ht,mt,h⟩ := feasible_of_order hB hc hi h0 hout hno
  exact reparameterize hB hc hi h0 ct ht mt h

theorem wild_order (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬ FlatAt (γ '' Icc (-B) B) (γ 0)) :
    let g := fun t => γ t - γ 0
    ¬ Outward g B ∨ Conflict g B := by
  dsimp only
  by_cases h : Outward (fun t => γ t - γ 0) B
  · right
    by_contra hn
    apply hw
    apply Rays.flat_at_sub
    rw [image_image]
    exact flat_of_order hB (hc.sub continuousOn_const)
      (fun _ h₁ _ h₂ he => hi h₁ h₂ (sub_left_inj.mp he)) (sub_self _) h hn
  · exact .inl h

end Quadrisecants.Branches

