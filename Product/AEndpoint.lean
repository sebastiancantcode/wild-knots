module

public import Product.Axis
public import Product.APrism
public import Product.ACollar

@[expose] public section

/-! Compare a finite ball chart to an open domain with compressible ends.
Cut out a small polyhedral neighborhood and compress the remaining domain
into a finite ball family minus that same neighborhood. -/

namespace WildKnot.Charts
noncomputable section
open Topology Set Module unitInterval
open Energy (Target GoodCover cells part inclusionEquiv inclusionEquiv₀ excision)

variable {N E : Type} [TopologicalSpace N] [CompactSpace N]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem Compressible.bound {B : Set E} {a : E → Angle} (hc : Compressible B a)
    (ho : IsOpen B) (ha : ∀ x ∈ B, ContinuousAt a x)
    {S Z : Set E} (hs : S ⊆ B) (hS : IsCompact S) (hz : Z ⊆ S)
    (L : ConvexCover Zᶜ) (p : C(↥(B \ Z),Target)) (hp : ∀ x, (p x).1 = a x.val) :
    ∃ c : ℕ, ∀ r, Module.Finite Coeff (cells p r).all.H₁ ∧
      finrank Coeff (cells p r).all.H₁ ≤ c := by
  obtain ⟨T,ht,hT,H,h₀,h₁,hp',hfix⟩ := hc S hs hS
  let : CompactSpace T := isCompact_iff_compactSpace.mp hT
  let k : C(↥T,E) := ⟨Subtype.val,continuous_subtypeVal⟩
  obtain ⟨b,hb,hb'⟩ := BallFamily.refine (K := k) ho (range_subset_iff.mpr fun x => ht x.property)
  let q : AngularAxis E := ⟨b,a,fun x hx => ha x (hb' hx)⟩
  let j : C(↥(B \ Z),↥B) := ContinuousMap.inclusion sdiff_subset
  let i : C(↥(b.inner \ Z),↥(B \ Z)) :=
    ContinuousMap.inclusion (fun _ h => ⟨hb' (b.inside h.1),h.2⟩)
  have nz (t : I) (x : ↥(B \ Z)) : (H (t,j x)).val ∉ Z := by
    intro h
    rw [hfix t _ (hz h)] at h
    exact x.property.2 h
  let f : C(↥(B \ Z),↥(b.inner \ Z)) := ⟨fun x => ⟨(H (1,j x)).val,
    hb ⟨⟨_,h₁ _⟩,rfl⟩,nz 1 x⟩, by fun_prop⟩
  let hom : (ContinuousMap.id ↥(B \ Z)).Homotopy (i.comp f) := {
    toFun := fun z => ⟨(H (z.1,j z.2)).val,(H _).property,nz _ _⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x => Subtype.ext (congrArg (fun z : ↥B => z.val) (h₀ (j x)))
    map_one_left := fun x => rfl }
  have flat (t : I) (x : ↥(B \ Z)) : (p (hom (t,x))).1 = (p x).1 := by
    rw [hp,hp]
    exact hp' t (j x)
  obtain ⟨W,hW⟩ := ConvexCover.axis q
  obtain ⟨D⟩ := (hW.inter L).good (p.comp i) (fun x => hp (i x))
  refine ⟨D.cost,fun r => ?_⟩
  let A := Energy.Compression.into p r hom flat
  obtain ⟨hf,hd⟩ := D.one_bound r
  have : Module.Finite Coeff (cells (p.comp i) r).all.complex.H₁ := hf
  exact ⟨Module.Finite.of_injective A.forward.induced A.injective,
    (LinearMap.finrank_le_finrank_of_injective A.injective).trans hd⟩


private theorem discrepancy {c : ℕ} {X Y : MV.Chain} (P : FiniteAxisPiece Y c)
    (e : X.H₁ ≃ₗ[Coeff] P.V.H₁) :
    finrank Coeff X.H₁ ≤ finrank Coeff Y.H₁ + 2 * c ∧
    finrank Coeff Y.H₁ ≤ finrank Coeff X.H₁ + 2 * c := by
  rw [e.finrank_eq]
  by_cases h : Module.Finite Coeff Y.H₁
  · obtain ⟨h₁,h₂⟩ := P.bounds h
    exact ⟨h₁.trans (Nat.add_le_add_left (by omega) _),h₂⟩
  · have h' := mt (Simple.finite_iff P).mpr h
    simp [finrank_of_not_finite h,finrank_of_not_finite h']

/-- The rank function from any compressible chart represents the same class
modulo bounded functions as that of a finite angular chart. -/
theorem endpoint [T2Space N] {u : C(N,Angle)} {K : C(N,E)} (m : C(↥((range K)ᶜ),Angle))
    {B : Set E} (ho : IsOpen B) (hk : range K ⊆ B) (a : E → Angle)
    (ha : ∀ x ∈ B, ContinuousAt a x)
    (hu : ∃ w : C(N,ℝ), ∀ x, a (K x) = u x + (w x : Angle))
    (hc : Compressible B a) (p : C(↥(B \ range K),Target))
    (hp : ∀ x, p x = (a x.val,m ⟨x.val,x.property.2⟩)) :
    ∃ q, AngularAxis.valid u K q ∧
      Close (counts K m q) (fun n => finrank Coeff (cells p (n+1)).all.H₁) := by
  obtain ⟨s,hs,hb⟩ := BallFamily.refine ho hk
  let q : AngularAxis E := ⟨s,a,fun x hx => ha x (hb hx)⟩
  let A := ExteriorCut.choose hs
  have h₁ : B \ A.Z ⊆ B \ range K := fun _ h => ⟨h.1,fun k => h.2 (A.inside k)⟩
  have h₂ : s.inner \ range K ⊆ B \ range K := fun _ h => ⟨hb (s.inside h.1),h.2⟩
  have h₃ : s.inner \ A.Z ⊆ B \ range K := fun _ h => h₁ ⟨hb (s.inside h.1),h.2⟩
  obtain ⟨c,hc'⟩ := hc.bound ho ha hb s.compact (A.sub.trans s.inside) A.tiles
    (p.comp (ContinuousMap.inclusion h₁)) (fun x => congrArg Prod.fst (hp _))
  obtain ⟨T,hT⟩ := ConvexCover.axis q
  obtain ⟨D⟩ := (hT.inter A.tiles).good (p.comp (ContinuousMap.inclusion h₃))
    (fun x => congrArg Prod.fst (hp _))
  have eq : phases K m q = p.comp (ContinuousMap.inclusion h₂) :=
    ContinuousMap.ext fun x => (hp (ContinuousMap.inclusion h₂ x)).symm
  let U : Set ↥(B \ range K) := Subtype.val ⁻¹' (B \ A.Z)
  let V : Set ↥(B \ range K) := Subtype.val ⁻¹' (s.inner \ range K)
  have hu' : IsOpen U := (ho.sdiff A.closed).preimage continuous_subtypeVal
  have hv' : IsOpen V := (s.isOpen.sdiff (isCompact_range K.continuous).isClosed).preimage
    continuous_subtypeVal
  have cover : U ∪ V = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x.val ∈ A.Z
    · exact Or.inr ⟨A.sub h,x.property.2⟩
    · exact Or.inl ⟨x.property.1,h⟩
  have seam : U ∩ V = Subtype.val ⁻¹' (s.inner \ A.Z) := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨x.property.1,h.2⟩,h.1,x.property.2⟩⟩
  refine ⟨q,⟨hs,hu⟩,2 * max c D.cost,fun n => ?_⟩
  let r := n + 1
  have whole := excision p r hu' hv'
  rw [cover, Energy.all] at whole
  let e := inclusionEquiv r p h₁
  let v := inclusionEquiv r p h₃
  let w := inclusionEquiv₀ r p h₃
  obtain ⟨fu,bu⟩ := hc' r
  obtain ⟨fv,bv⟩ := D.one_bound r
  obtain ⟨fw,bw⟩ := D.zero_bound r
  have : Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion h₃)) r).all.complex.H₀ := fw
  have : Module.Finite Coeff (cells (p.comp (ContinuousMap.inclusion h₃)) r).all.H₁ := fv
  let P : FiniteAxisPiece (cells p r).all.complex (max c D.cost) := by
    refine ⟨cells p r,part p r U,part p r V,?_,?_,?_,Module.Finite.equiv e,?_,?_,whole⟩
    · rw [Energy.inter,seam]
      exact Module.Finite.equiv w
    · rw [Energy.inter,seam]
      exact w.finrank_eq.symm.trans_le (bw.trans (le_max_right _ _))
    · rw [Energy.inter,seam]
      exact Module.Finite.equiv v
    · rw [Energy.inter,seam]
      exact v.finrank_eq.symm.trans_le (bv.trans (le_max_right _ _))
    · exact e.finrank_eq.symm.trans_le (bu.trans (le_max_left _ _))
  refine discrepancy (X := system K m q r) P ?_
  change (cells (phases K m q) r).all.H₁ ≃ₗ[Coeff] (part p r V).H₁
  rw [eq]
  exact inclusionEquiv r p h₂

end
end WildKnot.Charts
