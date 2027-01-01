import Quadrisecants.Angular
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Matching intervals in the coincidence set

Section 2.6 uses components which need not be compact. Cutting a preconnected
set by an injective real coordinate preserves preconnectedness over every
interval. Cutting by the *second* coordinate gives betweenness for the partner
map from the first projection to the second.
-/

noncomputable section
namespace Quadrisecants.Matching

open Set

section Cuts

variable {X : Type*} [TopologicalSpace X] {S A B : Set X} {f : X → ℝ}

/-- In a closed cover with at most one point of overlap on `S`, each side is
preconnected. This also covers cuts outside the range of the coordinate. -/
theorem cut (hs : IsPreconnected S) (ha : IsClosed A) (hb : IsClosed B)
    (hab : S ⊆ A ∪ B) (hone : (S ∩ (A ∩ B)).Subsingleton) :
    IsPreconnected (S ∩ A) := by
  refine isPreconnected_closed_iff.mpr ?_
  intro U V hu hv hcover hU hV
  by_contra h
  have meet {P Q : Set X} (hp : IsClosed P) (hq : IsClosed Q)
      (hc : S ∩ A ⊆ P ∪ Q) (hP : (S ∩ A ∩ P).Nonempty) (hQ : (S ∩ A ∩ Q).Nonempty)
      (hd : ¬ (S ∩ A ∩ (P ∩ Q)).Nonempty) :
      ∃ x ∈ S ∩ (A ∩ B), x ∈ P := by
    obtain ⟨p, ⟨hps, hpa⟩, hpp⟩ := hP
    obtain ⟨q, ⟨hqs, hqa⟩, hqq⟩ := hQ
    have hcov : S ⊆ (A ∩ P) ∪ (Q ∪ B) := by
      intro x hx
      rcases hab hx with hxa | hxb
      · rcases hc ⟨hx, hxa⟩ with hxp | hxq
        · exact .inl ⟨hxa, hxp⟩
        · exact .inr (.inl hxq)
      · exact .inr (.inr hxb)
    obtain ⟨x, hxs, ⟨hxa, hxp⟩, hx⟩ := isPreconnected_closed_iff.mp hs _ _
      (ha.inter hp) (hq.union hb) hcov ⟨p, hps, hpa, hpp⟩ ⟨q, hqs, .inl hqq⟩
    exact ⟨x, ⟨hxs, hxa, hx.resolve_left (fun hxq => hd ⟨x, ⟨hxs, hxa⟩, hxp, hxq⟩)⟩, hxp⟩
  obtain ⟨x, hx, hxu⟩ := meet hu hv hcover hU hV h
  obtain ⟨y, hy, hyv⟩ := meet hv hu (by rwa [union_comm]) hV hU (by rwa [inter_comm V U])
  exact h ⟨x, ⟨hx.1, hx.2.1⟩, hxu, (hone hx hy).symm ▸ hyv⟩

theorem cut_le (hs : IsPreconnected S) (hf : Continuous f) (hi : InjOn f S) (a : ℝ) :
    IsPreconnected (S ∩ f ⁻¹' Iic a) := by
  apply cut hs (isClosed_Iic.preimage hf) (isClosed_Ici.preimage hf)
    (fun x _ => le_total (f x) a)
  intro x hx y hy
  exact hi hx.1 hy.1 (le_antisymm (le_trans hx.2.1 hy.2.2) (le_trans hy.2.1 hx.2.2))

theorem cut_ge (hs : IsPreconnected S) (hf : Continuous f) (hi : InjOn f S) (a : ℝ) :
    IsPreconnected (S ∩ f ⁻¹' Ici a) := by
  apply cut hs (isClosed_Ici.preimage hf) (isClosed_Iic.preimage hf)
    (fun x _ => le_total a (f x))
  intro x hx y hy
  exact hi hx.1 hy.1 (le_antisymm (le_trans hx.2.2 hy.2.1) (le_trans hy.2.2 hx.2.1))

theorem cut_Icc (hs : IsPreconnected S) (hf : Continuous f) (hi : InjOn f S) (a b : ℝ) :
    IsPreconnected (S ∩ f ⁻¹' Icc a b) := by
  rw [← Ici_inter_Iic, preimage_inter, ← inter_assoc]
  exact cut_le (cut_ge hs hf hi a) hf (hi.mono inter_subset_left) b

/-- Includes open, half-open and unbounded subintervals. -/
theorem cut_interval (hs : IsPreconnected S) (hf : Continuous f) (hi : InjOn f S)
    {I : Set ℝ} (hI : OrdConnected I) : IsPreconnected (S ∩ f ⁻¹' I) := by
  refine isPreconnected_of_forall_pair ?_
  intro x hx y hy
  exact ⟨S ∩ f ⁻¹' uIcc (f x) (f y),
    inter_subset_inter_right _ (preimage_mono (hI.uIcc_subset hx.2 hy.2)),
    ⟨hx.1, left_mem_uIcc⟩, ⟨hy.1, right_mem_uIcc⟩, cut_Icc hs hf hi _ _⟩

end Cuts

variable {C : Set (ℝ × ℝ)}

theorem projections (hc : IsPreconnected C) :
    OrdConnected (Prod.fst '' C) ∧ OrdConnected (Prod.snd '' C) :=
  ⟨(hc.image _ continuous_fst.continuousOn).ordConnected,
   (hc.image _ continuous_snd.continuousOn).ordConnected⟩

/-- The partner of a parameter is read off from its unique pair in the graph. -/
def partner (h₁ : InjOn Prod.fst C) (h₂ : InjOn Prod.snd C) :
    (Prod.fst '' C) ≃ (Prod.snd '' C) :=
  (Equiv.Set.imageOfInjOn _ _ h₁).symm.trans (Equiv.Set.imageOfInjOn _ _ h₂)

theorem partner_mem (h₁ : InjOn Prod.fst C) (h₂ : InjOn Prod.snd C) (s : Prod.fst '' C) :
    ((s : ℝ), (partner h₁ h₂ s : ℝ)) ∈ C := by
  let e := Equiv.Set.imageOfInjOn _ _ h₁
  obtain ⟨p, rfl⟩ := e.surjective s
  change ((p.val).1, (e.symm (e p)).val.2) ∈ C
  rw [e.symm_apply_apply]
  exact p.property

/-- The partners of intermediate parameters are intermediate. To see this,
project the part cut out between the two partner values onto the first axis. -/
theorem partner_strict (hc : IsPreconnected C) (h₁ : InjOn Prod.fst C)
    (h₂ : InjOn Prod.snd C) :
    StrictMono (partner h₁ h₂) ∨ StrictAnti (partner h₁ h₂) := by
  let e := partner h₁ h₂
  have hm : Monotone e ∨ Antitone e := by
    apply monotone_or_antitone_iff_uIcc.mpr
    intro a b c h
    let I := uIcc (e a : ℝ) (e b : ℝ)
    have hcut : IsPreconnected (C ∩ Prod.snd ⁻¹' I) :=
      cut_Icc hc continuous_snd h₂ _ _
    have ho := (hcut.image _ continuous_fst.continuousOn).ordConnected
    have ha : (a : ℝ) ∈ Prod.fst '' (C ∩ Prod.snd ⁻¹' I) :=
      ⟨_, ⟨partner_mem h₁ h₂ a, left_mem_uIcc⟩, rfl⟩
    have hb : (b : ℝ) ∈ Prod.fst '' (C ∩ Prod.snd ⁻¹' I) :=
      ⟨_, ⟨partner_mem h₁ h₂ b, right_mem_uIcc⟩, rfl⟩
    have hc' : (c : ℝ) ∈ uIcc (a : ℝ) (b : ℝ) := mem_uIcc.mpr (mem_uIcc.mp h)
    obtain ⟨p, ⟨hp, hpI⟩, hpc⟩ := ho.uIcc_subset ha hb hc'
    have he := h₁ hp (partner_mem h₁ h₂ c) hpc
    rw [he] at hpI
    exact mem_uIcc.mpr (mem_uIcc.mp (show (e c : ℝ) ∈ I from hpI))
  exact hm.imp (fun h => h.strictMono_of_injective e.injective)
    (fun h => h.strictAnti_of_injective e.injective)

/-- A strictly monotone bijection of intervals is a homeomorphism, with
the target order reversed in the decreasing case. -/
theorem partner_continuous (hc : IsPreconnected C) (h₁ : InjOn Prod.fst C)
    (h₂ : InjOn Prod.snd C) :
    Continuous (partner h₁ h₂) ∧ Continuous (partner h₁ h₂).symm := by
  let _ := (projections hc).1
  let _ := (projections hc).2
  rcases partner_strict hc h₁ h₂ with h | h
  · let e : (Prod.fst '' C) ≃o (Prod.snd '' C) :=
      ⟨partner h₁ h₂, fun {_ _} => h.le_iff_le⟩
    exact ⟨e.continuous, e.symm.continuous⟩
  · let e : (Prod.fst '' C) ≃o (↥(Prod.snd '' C))ᵒᵈ :=
      ⟨partner h₁ h₂, fun {_ _} => h.dual_right.le_iff_le⟩
    exact ⟨e.continuous, e.symm.continuous⟩

/-- The partner as a bundled homeomorphism between the interval projections. -/
def partnerHomeomorph (hc : IsPreconnected C) (h₁ : InjOn Prod.fst C)
    (h₂ : InjOn Prod.snd C) : (Prod.fst '' C) ≃ₜ (Prod.snd '' C) where
  toEquiv := partner h₁ h₂
  continuous_toFun := (partner_continuous hc h₁ h₂).1
  continuous_invFun := (partner_continuous hc h₁ h₂).2

theorem partner_homeomorph (hc : IsPreconnected C) (h₁ : InjOn Prod.fst C)
    (h₂ : InjOn Prod.snd C) :
    ∃ e : (Prod.fst '' C) ≃ₜ (Prod.snd '' C), (StrictMono e ∨ StrictAnti e) ∧
      ∀ s : Prod.fst '' C, ((s : ℝ), (e s : ℝ)) ∈ C :=
  ⟨partnerHomeomorph hc h₁ h₂, partner_strict hc h₁ h₂, partner_mem h₁ h₂⟩

section Pairs

variable {Y : Type*} {h : ℝ → Y} {T : Set ℝ} {p q : ℝ × ℝ}

/-- The ordered coincidence set `E` of the punctured domain `T`. -/
def pairs (h : ℝ → Y) (T : Set ℝ) : Set (ℝ × ℝ) :=
  {p ∈ T ×ˢ T | p.1 < p.2 ∧ h p.1 = h p.2}

/-- Each repeated value determines its entire ordered pair. -/
theorem unique_pair (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hp : p ∈ pairs h T) (hq : q ∈ pairs h T) (he : h p.1 = h q.1) : p = q := by
  have fiber {x : ℝ × ℝ} (hx : x ∈ pairs h T) :
      ({x.1, x.2} : Set ℝ) = {s ∈ T | h s = h x.1} := by
    apply ((finite_singleton x.2).insert x.1).eq_of_subset_of_encard_le
    · exact pair_subset ⟨hx.1.1, rfl⟩ ⟨hx.1.2, hx.2.2.symm⟩
    · rw [encard_pair hx.2.1.ne]
      exact htwo _
  have hs := fiber hp
  rw [he, ← fiber hq] at hs
  rcases pair_eq_pair_iff.mp hs with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Prod.ext h₁ h₂
  · exact False.elim (hp.2.1.not_ge (by rw [h₁, h₂]; exact hq.2.1.le))

/-- On the whole coincidence set every parameter occurs at most once, even
when the two possible positions in an ordered pair are considered together. -/
theorem pair_projections (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hC : C ⊆ pairs h T) :
    InjOn Prod.fst C ∧ InjOn Prod.snd C ∧ Disjoint (Prod.fst '' C) (Prod.snd '' C) := by
  refine ⟨fun _ hp _ hq he => unique_pair htwo (hC hp) (hC hq) (congrArg h he), ?_, ?_⟩
  · intro x hx y hy he
    exact unique_pair htwo (hC hx) (hC hy)
      ((hC hx).2.2.trans ((congrArg h he).trans (hC hy).2.2.symm))
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have heq := unique_pair htwo (hC hy) (hC hx) ((hC hy).2.2.trans (congrArg h he))
    subst y
    exact (hC hx).2.1.ne he.symm

theorem pair_homeomorph (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hc : IsPreconnected C) (hC : C ⊆ pairs h T) :
    OrdConnected (Prod.fst '' C) ∧ OrdConnected (Prod.snd '' C) ∧
    Disjoint (Prod.fst '' C) (Prod.snd '' C) ∧
    ∃ e : (Prod.fst '' C) ≃ₜ (Prod.snd '' C), (StrictMono e ∨ StrictAnti e) ∧
      ∀ s : Prod.fst '' C, ((s : ℝ), (e s : ℝ)) ∈ C := by
  obtain ⟨h₁, h₂, hd⟩ := pair_projections htwo hC
  exact ⟨(projections hc).1, (projections hc).2, hd, partner_homeomorph hc h₁ h₂⟩

/-- A limiting pair within the domain and off the diagonal still belongs to
the original component. Neither the domain nor the component need be closed. -/
theorem limit_mem_component [TopologicalSpace Y] [T2Space Y] (hh : ContinuousOn h T)
    (hp : p ∈ pairs h T) (hq : q ∈ closure (connectedComponentIn (pairs h T) p))
    (hqt : q ∈ T ×ˢ T) (hneq : q.1 ≠ q.2) :
    q ∈ connectedComponentIn (pairs h T) p := by
  let K := connectedComponentIn (pairs h T) p
  have hK : K ⊆ pairs h T := connectedComponentIn_subset _ _
  have hle : q.1 ≤ q.2 := le_on_closure (fun _ hx => (hK hx).2.1.le)
    continuous_fst.continuousOn continuous_snd.continuousOn hq
  have he : EqOn (h ∘ Prod.fst) (h ∘ Prod.snd) K := fun _ hx => (hK hx).2.2
  have ht : K ⊆ (T ×ˢ T) ∩ closure K := fun _ hx => ⟨(hK hx).1, subset_closure hx⟩
  have heq := he.of_subset_closure (t := (T ×ˢ T) ∩ closure K)
    (hh.comp continuousOn_fst (fun _ hx => hx.1.1))
    (hh.comp continuousOn_snd (fun _ hx => hx.1.2)) ht inter_subset_right
  have hm : q ∈ pairs h T := ⟨hqt, hle.lt_of_ne hneq, heq ⟨hqt, hq⟩⟩
  have hk : IsPreconnected K := isPreconnected_connectedComponentIn
  have hk' : IsPreconnected (closure K ∩ pairs h T) :=
    hk.subset_closure (subset_inter subset_closure hK) inter_subset_left
  exact hk'.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hp), hp⟩
    inter_subset_right ⟨hq, hm⟩

end Pairs

section Angular

open Quadrisecants.Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E} {a b c : ℝ}

/-- The no-four hypothesis supplies the fiber bound on the punctured arc. -/
theorem angular_homeomorph (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hk : Local.marked (f '' Icc a b) = ∅) (hconn : IsPreconnected C)
    (hC : C ⊆ pairs (angular f (f c)) (punctured a b c)) :
    OrdConnected (Prod.fst '' C) ∧ OrdConnected (Prod.snd '' C) ∧
    Disjoint (Prod.fst '' C) (Prod.snd '' C) ∧
    ∃ e : (Prod.fst '' C) ≃ₜ (Prod.snd '' C), (StrictMono e ∨ StrictAnti e) ∧
      ∀ s : Prod.fst '' C, ((s : ℝ), (e s : ℝ)) ∈ C :=
  pair_homeomorph (fiber_encard_le_two hi hc hk) hconn hC

/-- Embeddedness forces one consistent strict radial order on each connected
family of double points. -/
theorem radial_order (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hc : c ∈ Icc a b) (hconn : IsPreconnected C)
    (hC : C ⊆ pairs (angular f (f c)) (punctured a b c)) :
    (∀ p ∈ C, ‖f p.1 - f c‖ < ‖f p.2 - f c‖) ∨
    (∀ p ∈ C, ‖f p.2 - f c‖ < ‖f p.1 - f c‖) := by
  let r := fun t => ‖f t - f c‖
  have hr : ContinuousOn r (Icc a b) := (hf.sub continuousOn_const).norm
  have hd : ContinuousOn (fun p => r p.1 - r p.2) C :=
    (hr.comp continuousOn_fst (fun _ hp => (hC hp).1.1.1)).sub
      (hr.comp continuousOn_snd (fun _ hp => (hC hp).1.2.1))
  have hn (p) (hp : p ∈ C) : r p.1 - r p.2 ≠ 0 :=
    sub_ne_zero.mpr (radii_ne hi hc (hC hp).1.1 (hC hp).1.2 (hC hp).2.1.ne (hC hp).2.2)
  rcases hconn.mapsTo_Ioi_or_Iio hd hn with h | h
  · exact .inr fun _ hp => sub_pos.mp (h hp)
  · exact .inl fun _ hp => sub_neg.mp (h hp)

end Angular

end Quadrisecants.Matching
