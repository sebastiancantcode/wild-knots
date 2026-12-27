module

public import Product.Ambient
public import Product.MEndpoint

@[expose] public section

/-!
# Detecting a branch inside a product chart

Use the Berry phase pulled back from the first factor only at the
starting end. At the other end any continuation will do.
-/
namespace WildKnot.Examples
noncomputable section
open Topology Set Multiplicity
open Ambient (Character Represents Rel)

variable {F Z S : Type} [TopologicalSpace F] [CompactSpace F] [T2Space F]
  [PathConnectedSpace F] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [TopologicalSpace S] [T2Space S]

theorem product_embedding (F : Type) [TopologicalSpace F] {L : Curves} (h : IsEmbedding L) :
    IsEmbedding (productCurve F L) :=
  h.prodMap IsEmbedding.id

def pull (F : Type) [TopologicalSpace F] {L : Curves} (m : Character L) :
    Character (productCurve F L) where
  toFun x := m ⟨x.val.1,fun ⟨z,h⟩ => x.property ⟨(z,x.val.2),Prod.ext h rfl⟩⟩
  continuous_toFun := m.continuous.comp (continuous_subtypeVal.fst.subtype_mk _)

variable (i : C(Z,S)) (d : C((ℂ × ℝ) × F,Z)) (hi : IsOpenEmbedding i) (hd : IsOpenEmbedding d)

def model (a : Simple.Branch) := i.comp (d.comp (productCurve F a.knot))

include hi hd in
omit [CompactSpace F] [T2Space F] [PathConnectedSpace F] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] [T2Space S] in
theorem model_embedding (a : Simple.Branch) : IsEmbedding (model i d a) :=
  hi.isEmbedding.comp (hd.isEmbedding.comp (product_embedding F a.embedding))

include hi hd in
theorem source (a : Simple.Branch) :
    ∃ (M : Character (model i d a)) (w : ℕ → ℕ),
      Represents Z (angular F) (model i d a) M w ∧
      Close (Simple.counts a.knot AngularAxis.standard) w := by
  obtain ⟨m,T,hT,hzero,hinit⟩ := initial F a.embedding
  have hT' : IsCompact (T ×ˢ (univ : Set F)) := hT.prod isCompact_univ
  have hz : ∀ x : ↥((range (productCurve F a.knot))ᶜ),
      x.val ∉ T ×ˢ (univ : Set F) → pull F m x = 0 :=
    fun x h => hzero _ (fun hx => h ⟨hx,trivial⟩)
  obtain ⟨M,hM⟩ := Ambient.extend (productCurve F a.knot) (i.comp d) (hi.comp hd)
    (pull F m) hT' hz
  let n : Character (d.comp (productCurve F a.knot)) := Ambient.restrict i hi M
  obtain ⟨q,p,hq,hp,hp',hc⟩ := product_endpoint a.valid d hd n
  refine ⟨M,_,Ambient.represents (K := d.comp (productCurve F a.knot)) (hd.isEmbedding.comp (product_embedding F a.embedding)) i hi M hq,?_⟩
  rw [← hinit p]
  · exact hc.symm
  intro z
  have hy : (z.1.val,z.2) ∉ range (productCurve F a.knot) :=
    fun ⟨x,h⟩ => z.1.property.2 ⟨x.1,congrArg Prod.fst h⟩
  have hx : d (z.1.val,z.2) ∉ range (d.comp (productCurve F a.knot)) :=
    fun ⟨x,h⟩ => hy ⟨x,hd.injective h⟩
  exact Prod.ext (hp z) ((hp' z hx).trans (DFunLike.congr_fun hM ⟨_,hy⟩))

include hi hd in
omit [PathConnectedSpace F] [T2Space S] in
theorem target (b : Simple.Branch) (M : Character (model i d b)) {v : ℕ → ℕ}
    (hv : Represents Z (angular F) (model i d b) M v) :
    ∃ p : C(↥(Energy.domain b.knot AngularAxis.standard) × F,Energy.Target),
      (∀ z, (p z).1 = AngularAxis.standard.angle z.1.val) ∧
      Close v (fun n => Module.finrank Coeff (Energy.cells p (n+1)).all.H₁) := by
  let L := d.comp (productCurve F b.knot)
  let n : Character L := Ambient.restrict i hi M
  obtain ⟨q,p,hq,hp,_,hc⟩ := product_endpoint b.valid d hd n
  have he : IsEmbedding L := hd.isEmbedding.comp (product_embedding F b.embedding)
  exact ⟨p,hp,(Ambient.unique hv (Ambient.represents (K := L) he i hi M hq)).trans hc⟩

include hi hd in
theorem distinguish :
    ∃ a : Simple.Words → Simple.Branch, ∀ x y,
      Rel Z (angular F) (model i d (a x)) (model i d (a y)) → x = y := by
  obtain ⟨a,_,sep⟩ := Multiplicity.branches F
  refine ⟨a,fun x y h => ?_⟩
  obtain ⟨M,w,hw,hx⟩ := source i d hi hd (a x)
  obtain ⟨M',v,hv,hwv⟩ := h M w hw
  obtain ⟨p,hp,hy⟩ := target i d hi hd (a y) M' hv
  exact sep x y ⟨p,hp,(hx.trans hwv).trans hy⟩

end
end WildKnot.Examples
