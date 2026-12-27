module

public import Product.Axis

@[expose] public section

/-! Coordinate independence in an arbitrary manifold. Pull a ball chart back
to a smaller chart in the other coordinates. Its inclusion can lose only
boundedly many classes, since the overlap admits a finite cover in the
smaller coordinates. Applying this in both directions avoids any regularity
assumption on the transition functions. -/

namespace WildKnot.Charts
noncomputable section
open Topology Module Set Chains
open Energy (Target cells part embeddingEquiv embeddingEquiv₀ excision)

variable {N E : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [T2Space N] in
private theorem finite_change {u : C(N,Angle)} {K : C(N,E)} (he : IsEmbedding K)
    (m : C(↥((range K)ᶜ),Angle)) {q p : AngularAxis E}
    (hq : AngularAxis.valid u K q) (hp : AngularAxis.valid u K p) (r : ℕ) :
    Module.Finite Coeff (system K m q r).H₁ ↔ Module.Finite Coeff (system K m p r).H₁ := by
  obtain ⟨s,g,B,hk,hd,hg⟩ := AngularAxis.common he hq hp
  let A := ExteriorCut.choose hk
  have hq' := hd.trans Set.inter_subset_left
  have hp' := hd.trans Set.inter_subset_right
  let U := A.axisPiece m q hq' r le_rfl
  let V := A.axisPiece m p hp' r le_rfl
  let e : U.V.H₁ ≃ₗ[Coeff] V.V.H₁ := innerPartEquiv K m hq' hp' g B hg r
  rw [Simple.finite_iff U,Simple.finite_iff V]
  exact ⟨fun _ => Module.Finite.equiv e,fun _ => Module.Finite.equiv e.symm⟩

private theorem one_sided {X Y : MV.Chain} {D : Cells} (U V : D.Part)
    (h : (U.union V).H₁ ≃ₗ[Coeff] Y.H₁) (e : X.H₁ ≃ₗ[Coeff] V.H₁)
    (h₀ : Module.Finite Coeff (U.inter V).complex.H₀)
    (h₁ : Module.Finite Coeff (U.inter V).H₁) (hf : Module.Finite Coeff Y.H₁) :
    Module.Finite Coeff X.H₁ ∧ finrank Coeff X.H₁ ≤
      finrank Coeff Y.H₁ + finrank Coeff (U.inter V).H₁ := by
  have : Module.Finite Coeff (U.union V).H₁ := Module.Finite.equiv h.symm
  obtain ⟨hfin,hb,_⟩ := (U.short V).rank_bounds
  let b := U.complex.prodEquiv V.complex
  have : Module.Finite Coeff (U.H₁ × V.H₁) := Module.Finite.equiv b
  let i := LinearMap.inr Coeff U.H₁ V.H₁
  have hi : Function.Injective i := fun _ _ e => congrArg Prod.snd e
  have : Module.Finite Coeff V.H₁ := Module.Finite.of_injective i hi
  rw [b.finrank_eq,h.finrank_eq] at hb
  rw [e.finrank_eq]
  exact ⟨Module.Finite.equiv e.symm, (LinearMap.finrank_le_finrank_of_injective hi).trans hb⟩

omit [T2Space N] in
/-- Comparison in one direction under an embedding defined near the core. -/
private theorem local_bound {K L : C(N,E)} (m : C(↥((range K)ᶜ),Angle))
    (m' : C(↥((range L)ᶜ),Angle)) (q p : AngularAxis E)
    (hk : range K ⊆ q.domain)
    (e : C(↥q.domain,E)) (he : IsOpenEmbedding e)
    (hdom : ∀ x, e x ∈ p.domain)
    (hcore : ∀ x, e ⟨K x,hk (mem_range_self x)⟩ = L x)
    (ha : ∀ x, p.angle (e x) = q.angle x.val)
    (hm : ∀ x, ∀ h : x.val ∉ range K, ∀ h' : e x ∉ range L,
      m' ⟨e x,h'⟩ = m ⟨x.val,h⟩) :
    ∃ c : ℕ, ∀ n, Module.Finite Coeff (system L m' p (n+1)).H₁ →
      Module.Finite Coeff (system K m q (n+1)).H₁ ∧ counts K m q n ≤ counts L m' p n + c := by
  let A := ExteriorCut.choose (s := q.s) hk
  let j := ContinuousMap.inclusion (show domain K q ⊆ q.domain from sdiff_subset)
  have hj : IsOpenEmbedding j := IsOpenEmbedding.inclusion (show domain K q ⊆ q.domain from sdiff_subset)
    ((q.isOpen.sdiff (isCompact_range K.continuous).isClosed).preimage continuous_subtypeVal)
  have avoid (x : ↥(domain K q)) : e (j x) ∉ range L := by
    rintro ⟨y,hy⟩
    have h := he.injective ((hcore y).trans hy)
    exact x.property.2 ⟨y,congrArg Subtype.val h⟩
  let f : C(↥(domain K q),↥(domain L p)) := ⟨fun x => ⟨e (j x),hdom _,avoid x⟩,
    (e.continuous.comp j.continuous).subtype_mk _⟩
  have hf : IsOpenEmbedding f := IsOpenEmbedding.of_comp f
    (p.isOpen.sdiff (isCompact_range L.continuous).isClosed).isOpenEmbedding_subtypeVal (he.comp hj)
  let g := f.comp (ContinuousMap.inclusion (A.outerIncl q))
  have hg : IsEmbedding g := hf.isEmbedding.comp (IsEmbedding.inclusion (A.outerIncl q))
  let P := phases L m' p
  have eq : P.comp f = phases K m q := ContinuousMap.ext fun x =>
    Prod.ext (ha (j x)) (hm (j x) x.property.2 (avoid x))
  let Z : Set ↥q.domain := Subtype.val ⁻¹' A.Z
  have hz : IsCompact Z := by
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    unfold Z
    rw [Subtype.image_preimage_coe,inter_eq_right.mpr (show A.Z ⊆ q.domain from A.sub)]
    exact q.s.compact.of_isClosed_subset A.closed (A.sub.trans q.s.inside)
  let U : Set ↥(domain L p) := Subtype.val ⁻¹' (e '' Z)ᶜ
  have hu : IsOpen U := (hz.image e.continuous).isClosed.isOpen_compl.preimage continuous_subtypeVal
  have cover : U ∪ range f = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x.val ∈ e '' Z
    · obtain ⟨y,hy,hyx⟩ := h
      have a : y.val ∉ range K := by
        rintro ⟨z,hz⟩
        exact x.property.2 ⟨z,(hcore z).symm.trans
          ((congrArg e (Subtype.ext hz)).trans hyx)⟩
      exact Or.inr ⟨⟨y.val,y.property,a⟩,Subtype.ext hyx⟩
    · exact Or.inl h
  have seam : U ∩ range f = range g := by
    ext x
    constructor
    · rintro ⟨hx,y,rfl⟩
      exact ⟨⟨y.val,y.property.1,fun h => hx ⟨j y,h,rfl⟩⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      refine ⟨?_,_,rfl⟩
      rintro ⟨y,hy,hyz⟩
      have h : y = j (ContinuousMap.inclusion (A.outerIncl q) z) := he.injective hyz
      rw [h] at hy
      exact z.property.2 hy
  let D := A.outerCover q m
  refine ⟨D.cost,fun n hn => ?_⟩
  let r := n+1
  have whole := excision P r hu hf.isOpen_range
  rw [cover,Energy.all] at whole
  have inside := embeddingEquiv P r f hf.isEmbedding
  rw [eq] at inside
  have b₀ := embeddingEquiv₀ P r g hg
  have b₁ := embeddingEquiv P r g hg
  have eq' : P.comp g = (phases K m q).comp (ContinuousMap.inclusion (A.outerIncl q)) :=
    congrArg (fun t => t.comp (ContinuousMap.inclusion (A.outerIncl q))) eq
  rw [eq'] at b₀ b₁
  have e' : (part P r U).inter (part P r (range f)) = part P r (range g) := by
    rw [Energy.inter,seam]
  have h₀ := (D.zero_bound r).1
  obtain ⟨h₁,bd⟩ := D.one_bound r
  obtain ⟨h,le⟩ := one_sided (X := system K m q r) (Y := system L m' p r)
    (part P r U) (part P r (range f)) whole inside
    (by rw [e']; exact Module.Finite.equiv b₀) (by rw [e']; exact Module.Finite.equiv b₁) hn
  rw [e'] at le
  exact ⟨h, le.trans (Nat.add_le_add_left (b₁.finrank_eq.symm.trans_le bd) _)⟩


private def LeCounts {K L : C(N,E)} (m : C(↥((range K)ᶜ),Angle))
    (m' : C(↥((range L)ᶜ),Angle)) (q p : AngularAxis E) : Prop :=
  ∃ c : ℕ, ∀ n, Module.Finite Coeff (system L m' p (n+1)).H₁ →
    Module.Finite Coeff (system K m q (n+1)).H₁ ∧ counts K m q n ≤ counts L m' p n + c

omit [CompactSpace N] [T2Space N] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem close_of_both {K L : C(N,E)} {m : C(↥((range K)ᶜ),Angle)}
    {m' : C(↥((range L)ᶜ),Angle)} {q p : AngularAxis E}
    (f : LeCounts m m' q p) (g : LeCounts m' m p q) :
    Close (counts K m q) (counts L m' p) := by
  obtain ⟨a,ha⟩ := f
  obtain ⟨b,hb⟩ := g
  refine ⟨max a b,fun n => ?_⟩
  by_cases h : Module.Finite Coeff (system K m q (n+1)).H₁
  · obtain ⟨h',hg⟩ := hb n h
    have hf := (ha n h').2
    omega
  · have h' := mt (fun h => (ha n h).1) h
    simp [counts,finrank_of_not_finite h,finrank_of_not_finite h']

private theorem directional {u : C(N,Angle)} {K L : C(N,E)} (he : IsEmbedding K)
    {V : Set E} (hv : IsOpen V) (hK : range K ⊆ V) (d : C(↥V,E)) (hd : IsOpenEmbedding d)
    (hdK : ∀ x, d ⟨K x,hK (mem_range_self x)⟩ = L x)
    (m : C(↥((range K)ᶜ),Angle)) (m' : C(↥((range L)ᶜ),Angle))
    (hm : ∀ y : ↥V, ∀ h : y.val ∉ range K, ∀ h' : d y ∉ range L,
      m' ⟨d y,h'⟩ = m ⟨y.val,h⟩)
    {q p : AngularAxis E} (hq : AngularAxis.valid u K q) (hp : AngularAxis.valid u L p) :
    LeCounts m m' q p := by
  classical
  let T := Subtype.val '' (d ⁻¹' p.domain)
  have ht : IsOpen T := hv.isOpenEmbedding_subtypeVal.isOpenMap _
    (p.isOpen.preimage d.continuous)
  have hs : range K ⊆ T := by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨K x,hK (mem_range_self x)⟩,?_,rfl⟩
    change d ⟨K x,_⟩ ∈ p.domain
    rw [hdK]
    exact hp.1 (mem_range_self x)
  obtain ⟨s,hin,hout⟩ := BallFamily.refine ht hs
  have sv : s.outer ⊆ V := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := hout hx
    exact y.property
  have sd (x : ↥V) (h : x.val ∈ s.outer) : d x ∈ p.domain := by
    obtain ⟨y,hy,hxy⟩ := hout h
    exact (show y = x from Subtype.ext hxy) ▸ (show d y ∈ p.domain from hy)
  let a (x : E) := if h : x ∈ V then p.angle (d ⟨x,h⟩) else 0
  have eq : a ∘ (Subtype.val : ↥V → E) = p.angle ∘ d := by
    funext x
    simp [a,x.property]
  have ca (x : E) (hx : x ∈ s.outer) : ContinuousAt a x := by
    apply (hv.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x,sv hx⟩)).mp
    rw [eq]
    exact (p.continuousAt (sd _ hx)).comp d.continuous.continuousAt
  let b : AngularAxis E := ⟨s,a,ca⟩
  have hsub : b.domain ⊆ V := s.inside.trans sv
  let e := d.comp (ContinuousMap.inclusion hsub)
  have e₁ : IsOpenEmbedding e := hd.comp (IsOpenEmbedding.inclusion hsub
    (s.isOpen.preimage continuous_subtypeVal))
  have e₂ (x : ↥b.domain) : p.angle (e x) = b.angle x.val :=
    (congrFun eq (Set.inclusion hsub x)).symm
  have hb : AngularAxis.valid u K b := by
    obtain ⟨w,hw⟩ := hp.2
    refine ⟨hin,w,fun x => ?_⟩
    exact (e₂ ⟨K x,hin (mem_range_self x)⟩).symm.trans
      ((congrArg p.angle (hdK x)).trans (hw x))
  obtain ⟨r,hr⟩ := change he m hq hb
  obtain ⟨c,hc⟩ := local_bound m m' b p hin e e₁
    (fun x => sd _ (s.inside x.property)) hdK e₂
    (fun x => hm (Set.inclusion hsub x))
  refine ⟨r+c,fun n hn => ?_⟩
  obtain ⟨hf,le⟩ := hc n hn
  have h := (hr n).1
  exact ⟨(finite_change he m hq hb _).mpr hf,by omega⟩

theorem transition {u : C(N,Angle)} {K L : C(N,E)} (he : IsEmbedding K) (he' : IsEmbedding L)
    {V W : Set E} (hv : IsOpen V) (hw : IsOpen W) (hK : range K ⊆ V)
    (d : ↥V ≃ₜ ↥W) (hd : ∀ x, (d ⟨K x,hK (mem_range_self x)⟩).val = L x)
    (m : C(↥((range K)ᶜ),Angle)) (m' : C(↥((range L)ᶜ),Angle))
    (hm : ∀ y : ↥V, ∀ h : y.val ∉ range K, ∀ h' : (d y).val ∉ range L,
      m' ⟨(d y).val,h'⟩ = m ⟨y.val,h⟩)
    {q p : AngularAxis E} (hq : AngularAxis.valid u K q) (hp : AngularAxis.valid u L p) :
    Close (counts K m q) (counts L m' p) := by
  have hL : range L ⊆ W := by
    rintro _ ⟨x,rfl⟩
    rw [←hd]
    exact (d _).property
  have hd' (x) : (d.symm ⟨L x,hL (mem_range_self x)⟩).val = K x := by
    have h : d.symm ⟨L x,hL (mem_range_self x)⟩ = ⟨K x,hK (mem_range_self x)⟩ :=
      d.symm_apply_eq.mpr (Subtype.ext (hd x).symm)
    exact congrArg (fun y : ↥V => y.val) h
  refine close_of_both
    (directional he hv hK ⟨_,continuous_subtypeVal.comp d.continuous⟩
      (hw.isOpenEmbedding_subtypeVal.comp d.isOpenEmbedding) hd m m' hm hq hp)
    (directional he' hw hL ⟨_,continuous_subtypeVal.comp d.symm.continuous⟩
      (hv.isOpenEmbedding_subtypeVal.comp d.symm.isOpenEmbedding) hd' m' m ?_ hp hq)
  intro y h h'
  obtain ⟨x,rfl⟩ := d.surjective y
  have h₁ : x.val ∉ range K := by simpa using (show (d.symm (d x)).val ∉ range K from h')
  exact (congrArg m (Subtype.ext (congrArg (fun y : ↥V => y.val) (d.symm_apply_apply x)))).trans
    (hm x h₁ h).symm


section Manifold
variable {S : Type} [TopologicalSpace S] {K L : C(N,E)}
  (i j : C(E,S)) (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
  (hij : ∀ x, i (K x) = j (L x))

include hi hj hij
private theorem directional_open {u : C(N,Angle)} (he : IsEmbedding K)
    (m : C(↥((range K)ᶜ),Angle)) (m' : C(↥((range L)ᶜ),Angle))
    (hm : ∀ (x : ↥((range K)ᶜ)) (y : ↥((range L)ᶜ)), i x.val = j y.val → m' y = m x)
    {q p : AngularAxis E} (hq : AngularAxis.valid u K q) (hp : AngularAxis.valid u L p) :
    LeCounts m m' q p := by
  let V := i ⁻¹' range j
  have hv : IsOpen V := hj.isOpen_range.preimage i.continuous
  have hK : range K ⊆ V := by
    rintro _ ⟨x,rfl⟩
    exact ⟨L x,(hij x).symm⟩
  let e := hj.isEmbedding.toHomeomorph
  let d : C(↥V,E) := ⟨fun x => e.symm ⟨i x.val,x.property⟩,
    e.symm.continuous.comp ((i.continuous.comp continuous_subtypeVal).subtype_mk _)⟩
  have hd (x : ↥V) : j (d x) = i x.val := congrArg
    (fun y : ↥(range j) => y.val) (e.apply_symm_apply ⟨i x.val,x.property⟩)
  have ho : IsOpenEmbedding d := by
    apply IsOpenEmbedding.of_comp d hj
    rw [show j ∘ d = i ∘ Subtype.val from funext hd]
    exact hi.comp hv.isOpenEmbedding_subtypeVal
  exact directional he hv hK d ho (fun x => hj.injective ((hd _).trans (hij x))) m m'
    (fun y _ _ => hm _ _ (hd y).symm) hq hp

/-- Open coordinate systems in a common space give the same count class
when the embeddings and meridional coordinates agree on the overlap. -/
theorem transition_open {u : C(N,Angle)} (he : IsEmbedding K) (he' : IsEmbedding L)
    (m : C(↥((range K)ᶜ),Angle)) (m' : C(↥((range L)ᶜ),Angle))
    (hm : ∀ (x : ↥((range K)ᶜ)) (y : ↥((range L)ᶜ)), i x.val = j y.val → m' y = m x)
    {q p : AngularAxis E} (hq : AngularAxis.valid u K q) (hp : AngularAxis.valid u L p) :
    Close (counts K m q) (counts L m' p) :=
  close_of_both (directional_open i j hi hj hij he m m' hm hq hp)
    (directional_open j i hj hi (fun x => (hij x).symm) he' m' m
      (fun x y e => (hm y x e.symm).symm) hp hq)

end Manifold
end
end WildKnot.Charts
