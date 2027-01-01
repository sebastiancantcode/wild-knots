import Quadrisecants.BoundaryGrid

/-!
Trace a finite set of small chart circles and join them in the complement.
No connected set meeting the obstacle can then reach the prescribed compact
target without meeting this path.
-/
namespace Quadrisecants.BoundaryGrid
open Set Metric Reclock
noncomputable section

variable {S : Type*} [TopologicalSpace S] [T2Space S] {K C : Set S}

namespace Disk

omit [T2Space S] in
theorem circle (D : Disk S) :
    ∃ x y : S, ∃ p : Path x y, range p = D.core \ D.inner ∧ (range p).Nontrivial := by
  let a (t : unitInterval) := D.r • θ t
  have ha (t) : ‖a t‖ = D.r := by
    unfold a
    rw [norm_smul_of_nonneg D.pos.le,norm_θ,mul_one]
  have hs : MapsTo a univ (closedBall 0 1) := fun t _ =>
    mem_closedBall_zero_iff.mpr ((ha t).trans_le D.lt.le)
  have ca : Continuous a := (continuous_const (y := D.r)).smul continuous_θ
  have cf : Continuous (D.f ∘ a) := continuousOn_univ.mp
    (D.cont.comp ca.continuousOn hs)
  let p : Path (D.f (a 0)) (D.f (a 1)) := ⟨⟨D.f ∘ a,cf⟩,rfl,rfl⟩
  have eq : range p = D.core \ D.inner := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      refine ⟨⟨a t,mem_closedBall_zero_iff.mpr (ha t).le,rfl⟩,?_⟩
      rintro ⟨z,hz,e⟩
      have h := D.inj (ball_subset_closedBall (ball_subset_ball D.lt.le hz)) (hs (mem_univ t)) e
      exact (ha t).not_lt (mem_ball_zero_iff.mp (h ▸ hz))
    · rintro ⟨⟨z,hz,rfl⟩,hn⟩
      have he : ‖z‖ = D.r := (mem_closedBall_zero_iff.mp hz).eq_or_lt.resolve_right
        (fun lt => hn ⟨z,mem_ball_zero_iff.mpr lt,rfl⟩)
      have hn' : D.r⁻¹ • z ∈ sphere (0:ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_of_nonneg D.pos.le,he,
          inv_mul_cancel₀ D.pos.ne']
      obtain ⟨t,ht⟩ := range_θ.symm.subset hn'
      exact ⟨t,congrArg D.f (show a t = z by unfold a; rw [ht,smul_inv_smul₀ D.pos.ne'])⟩
  obtain ⟨t,ht⟩ := range_θ.symm.subset (show (-1 : ℂ) ∈ sphere 0 1 by simp)
  refine ⟨_,_,p,eq,p 0,mem_range_self _,p t,mem_range_self _,?_⟩
  intro h
  have e : θ 0 = θ t := smul_right_injective ℂ D.pos.ne'
    (D.inj (hs (mem_univ 0)) (hs (mem_univ t)) h)
  rw [θ_zero,ht] at e
  norm_num at e

theorem small (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (cl : IsClosed K) (ne : K.Nonempty) {x : S} (hx : x ∉ K) :
    ∃ D : Disk S, x ∈ D.inner ∧ D.outer ⊆ Kᶜ := by
  obtain ⟨o,ho⟩ := ne
  obtain ⟨e⟩ := charts o
  let i : ℂ → S := Subtype.val ∘ e.symm
  have ci : Continuous i := continuous_subtype_val.comp e.symm.continuous
  have ii : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  have oi : IsOpenMap i := isOpen_compl_singleton.isOpenMap_subtype_val.comp e.symm.isOpenMap
  let z := e ⟨x, show x ≠ o from fun eq => hx (eq.symm ▸ ho)⟩
  have iz : i z = x := congrArg Subtype.val (e.symm_apply_apply _)
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp
    ((cl.isOpen_compl.preimage ci).mem_nhds (show i z ∉ K from iz.symm ▸ hx))
  let f := i ∘ (Homeomorph.addLeft z) ∘ fun w : ℂ => r • w
  have cf : Continuous f := ci.comp ((Homeomorph.addLeft z).continuous.comp
    (show Continuous (fun w : ℂ => r • w) by fun_prop))
  have of' : IsOpenMap f := oi.comp ((Homeomorph.addLeft z).isOpenMap.comp (isOpenMap_smul₀ hr.ne'))
  have jf : Function.Injective f := ii.comp
    ((Homeomorph.addLeft z).injective.comp (smul_right_injective ℂ hr.ne'))
  let D : Disk S := ⟨f,cf.continuousOn,jf.injOn,fun W _ => of' W,
    1/2,by norm_num,by norm_num⟩
  refine ⟨D,⟨0,mem_ball_self D.pos,by simp [D,f,iz]⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  apply hs (a := z + r • w)
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hw)

end Disk

def Blocks (K C : Set S) : Prop :=
  ∃ x y : S, ∃ p : Path x y, range p ⊆ Kᶜ ∧ (range p).Nontrivial ∧
    ∀ U : Set S, IsPreconnected U → U ⊆ (range p)ᶜ → (U ∩ K).Nonempty → Disjoint U C

theorem Disk.blocks (D : Disk S) (h : D.outer ⊆ Kᶜ) : Blocks K D.inner := by
  obtain ⟨x,y,p,hp,hn⟩ := D.circle
  refine ⟨x,y,p,hp.subset.trans (sdiff_subset.trans (D.core_outer.trans h)),hn,?_⟩
  intro U hc hs hk
  have cov : U ⊆ D.inner ∪ D.coreᶜ := by
    intro u hu
    exact or_iff_not_imp_left.mpr fun n hc => hs hu (hp.symm.subset ⟨hc,n⟩)
  apply disjoint_iff_inter_eq_empty.mpr
  by_contra hne
  obtain ⟨a,hu,ha⟩ := hk
  obtain ⟨b,_,hb,hb'⟩ := hc _ _ D.open_inner D.compact_core.isClosed.isOpen_compl cov
    (nonempty_iff_ne_empty.mpr hne) ⟨a,hu,fun h' => h (D.core_outer h') ha⟩
  exact hb' (D.inner_core hb)

theorem barrier (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (cl : IsClosed K) (ne : K.Nonempty) (pc : IsPathConnected Kᶜ)
    (hc : IsCompact C) (off : C ⊆ Kᶜ) : Blocks K C := by
  have mono {U V : Set S} (h : U ⊆ V) (b : Blocks K V) : Blocks K U := by
    obtain ⟨x,y,p,hs,hn,hb⟩ := b
    exact ⟨x,y,p,hs,hn,fun T ht sub hit => (hb T ht sub hit).mono_right h⟩
  apply hc.induction_on (p := Blocks K)
  · obtain ⟨x,hx⟩ := pc.nonempty
    obtain ⟨D,_,hs⟩ := Disk.small charts cl ne hx
    exact mono (empty_subset _) (D.blocks hs)
  · exact fun _ _ => mono
  · rintro U V ⟨x,y,p,hs,hn,hb⟩ ⟨z,w,q,ht,_,hc⟩
    obtain ⟨a,ha⟩ := pc.joinedIn y (hs p.target_mem_range) z (ht q.source_mem_range)
    refine ⟨x,w,p.trans (a.trans q),?_⟩
    rw [Path.trans_range,Path.trans_range]
    refine ⟨union_subset hs (union_subset (range_subset_iff.mpr ha) ht),
      hn.mono subset_union_left,?_⟩
    intro T c sub hit
    exact disjoint_union_right.mpr
      ⟨hb T c (fun _ h h' => sub h (Or.inl h')) hit,
       hc T c (fun _ h h' => sub h (Or.inr (Or.inr h'))) hit⟩
  · intro x hx
    obtain ⟨D,hx',hs⟩ := Disk.small charts cl ne (off hx)
    exact ⟨D.inner,mem_nhdsWithin_of_mem_nhds (D.open_inner.mem_nhds hx'),D.blocks hs⟩

end
end Quadrisecants.BoundaryGrid
