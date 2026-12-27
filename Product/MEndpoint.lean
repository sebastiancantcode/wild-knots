module

public import Product.AEndpoint
public import Product.MInitial
public import Product.Extension

@[expose] public section

/-!
# The angular chart at a product endpoint

Transport the vertical-axis chart through the open embedding of the
ambient product. Its complement of the product knot is exactly the
product of the punctured chart with the compact factor. Compression
of the ends therefore identifies its rank sequence, up to a bounded
error, with that of a finite angular chart.
-/

namespace WildKnot.Multiplicity
open Set Topology Energy
noncomputable section

def productCurve (F : Type) [TopologicalSpace F] (L : Curves) :
    C(Circle × F,(ℂ × ℝ) × F) :=
  L.prodMap (ContinuousMap.id F)

def angular (F : Type) [TopologicalSpace F] : C(Circle × F,Angle) :=
  Placement.param.toContinuousMap.comp ContinuousMap.fst

variable {F Z : Type} [TopologicalSpace F] [CompactSpace F] [T2Space F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem product_endpoint {L : Curves} (hv : AngularAxis.valid L AngularAxis.standard)
    (d : C((ℂ × ℝ) × F,Z)) (hd : IsOpenEmbedding d)
    (m : Ambient.Character (d.comp (productCurve F L))) :
    ∃ (q : Charts.AngularAxis Z) (p : C(↥(domain L AngularAxis.standard) × F,Target)),
      Charts.AngularAxis.valid (angular F) (d.comp (productCurve F L)) q ∧
      (∀ z, (p z).1 = AngularAxis.standard.angle z.1.val) ∧
      (∀ z, ∀ h : d (z.1.val,z.2) ∉ range (d.comp (productCurve F L)),
        (p z).2 = m ⟨d (z.1.val,z.2),h⟩) ∧
      Close (Charts.counts (d.comp (productCurve F L)) m q)
        (fun n => Module.finrank Coeff (cells p (n+1)).all.H₁) := by
  let K := d.comp (productCurve F L)
  let g : ↥AngularAxis.standard.domain × F → Z := fun z => d (z.1.val,z.2)
  have hg : IsOpenEmbedding g :=
    hd.comp (AngularAxis.standard.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id)
  let B := range g
  let θ : ↥AngularAxis.standard.domain × F → Angle :=
    fun z => AngularAxis.standard.angle z.1.val
  let a := Function.extend g θ (fun _ => 0)
  have he (z) : a (g z) = AngularAxis.standard.angle z.1.val :=
    hg.injective.extend_apply _ _ _
  have ha : ∀ x ∈ B, ContinuousAt a x := by
    rintro _ ⟨z,rfl⟩
    apply (hg.continuousAt_iff (g := a)).mp
    rw [show a ∘ g = θ from funext he]
    exact (AngularAxis.standard.continuousAt z.1.property).comp
      (f := fun z : ↥AngularAxis.standard.domain × F => z.1.val)
      (continuous_fst.subtypeVal.continuousAt)
  obtain ⟨hl,w,hw⟩ := hv
  let liftL (z : Circle × F) : ↥AngularAxis.standard.domain × F :=
    (⟨L z.1,hl (mem_range_self _)⟩,z.2)
  have hk : range K ⊆ B := by
    rintro _ ⟨z,rfl⟩
    exact ⟨liftL z,rfl⟩
  have hu : ∃ v : C(Circle × F,ℝ), ∀ z, a (K z) = angular F z + (v z : Angle) :=
    ⟨w.comp ContinuousMap.fst,fun z => (he (liftL z)).trans (hw z.1)⟩
  have hc : Charts.Compressible B a :=
    Charts.Collar.product hg.isEmbedding.toHomeomorph he
  let P : C(↥(B \ range K),Target) :=
    ⟨fun x => (a x.val,m ⟨x.val,x.property.2⟩),
      (continuous_iff_continuousAt.mpr (fun x => (ha x.val x.property.1).comp
        continuousAt_subtypeVal)).prodMk
        (m.continuous.comp (continuous_subtypeVal.subtype_mk _))⟩
  obtain ⟨q,hq,close⟩ := Charts.endpoint m hg.isOpen_range hk a ha hu hc P (fun _ => rfl)
  have avoid (z : ↥(domain L AngularAxis.standard) × F) : d (z.1.val,z.2) ∉ range K := by
    rintro ⟨y,hy⟩
    have hh : (L y.1,y.2) = (z.1.val,z.2) := hd.injective hy
    exact z.1.property.2 ⟨y.1,congrArg Prod.fst hh⟩
  let j : C(↥(domain L AngularAxis.standard) × F,↥(B \ range K)) :=
    ⟨fun z => ⟨d (z.1.val,z.2),⟨(⟨z.1.val,z.1.property.1⟩,z.2),rfl⟩,avoid z⟩,
      (d.continuous.comp (continuous_fst.subtypeVal.prodMk continuous_snd)).subtype_mk _⟩
  have hj : IsEmbedding j :=
    IsEmbedding.of_comp j.continuous continuous_subtypeVal
      (hd.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id))
  have hj' : range j = univ := by
    apply eq_univ_of_forall
    rintro ⟨_,⟨z,rfl⟩,hz⟩
    have hx : z.1.val ∉ range L := by
      rintro ⟨x,hx⟩
      exact hz ⟨(x,z.2),congrArg d (Prod.ext hx rfl)⟩
    exact ⟨(⟨z.1.val,z.1.property,hx⟩,z.2),rfl⟩
  refine ⟨q,P.comp j,hq,fun z => he (⟨z.1.val,z.1.property.1⟩,z.2),fun _ _ => rfl,?_⟩
  have eq (n : ℕ) : Module.finrank Coeff (cells (P.comp j) (n+1)).all.H₁ =
      Module.finrank Coeff (cells P (n+1)).all.H₁ := by
    have hr := (embeddingEquiv P (n+1) j hj).finrank_eq
    rw [hj',Energy.all] at hr
    exact hr
  rw [funext eq]
  exact close

end
end WildKnot.Multiplicity
