module

public import WildKnot.BoundedMayer
public import WildKnot.GraphPartIncl

@[expose] public section

/-!
# The two terms of the Mayer–Vietoris splitting

The homology of the union is determined up to isomorphism by the two
maps from the overlap in degrees zero and one. The overlap may have
nonzero zeroth homology and infinite-dimensional first homology.
-/

namespace WildKnot.MV.Short
open Module
noncomputable section
variable {A B C : Chain} {F : Map A B} {G : Map B C} (h : Short F G)
include h

/-- Lift a representative of a class to a chain in the two pieces and
take the class of its boundary in the overlap. -/
theorem connecting_exact :
    ∃ δ : C.H₁ →ₗ[Coeff] A.H₀, Function.Exact G.induced δ ∧
      Function.Exact δ F.induced₀ := by
  obtain ⟨s,hs⟩ := C.boundaries.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  obtain ⟨t,ht⟩ := G.f₁.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.surj₁)
  obtain ⟨q,hq⟩ := F.f₀.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.inj₀)
  let lift := t.comp (C.cycles.subtype.comp s)
  let bd := q.comp (B.d₁.comp lift)
  let δ := (LinearMap.range A.d₁).mkQ.comp bd
  have el (x : C.H₁) : G.f₁ (lift x) = (s x).val := DFunLike.congr_fun ht (s x).val
  have ec (x : C.H₁) : C.cls (s x).val (s x).property = x := DFunLike.congr_fun hs x
  have eb (x : C.H₁) : F.f₀ (bd x) = B.d₁ (lift x) := by
    have hz : G.f₀ (B.d₁ (lift x)) = 0 := by
      rw [← G.comm₁,el]
      exact (s x).property
    obtain ⟨v,hv⟩ := (h.exact₀ _).mp hz
    change F.f₀ (q (B.d₁ (lift x))) = _
    rw [← hv,show q (F.f₀ v) = v from DFunLike.congr_fun hq v]
  refine ⟨δ,?_,?_⟩
  · intro x
    constructor
    · intro hz
      obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range A.d₁)).mp
        (show (LinearMap.range A.d₁).mkQ (bd x) = 0 from hz)
      have hc : B.d₁ (lift x - F.f₁ u) = 0 := by
        rw [map_sub,F.comm₁,hu,eb,sub_self]
      refine ⟨B.cls _ hc,?_⟩
      rw [G.induced_cls]
      refine Eq.trans ?_ (ec x)
      apply (C.cls_eq _ _).mpr
      exact ⟨0,by rw [map_sub,h.exact₁.apply_apply_eq_zero,sub_zero,el,sub_self,map_zero]⟩
    · rintro ⟨y,hy⟩
      obtain ⟨v,hv,rfl⟩ := B.represent y
      rw [G.induced_cls] at hy
      obtain ⟨z,hz⟩ := (C.cls_eq _ _).mp ((ec x).trans hy.symm)
      obtain ⟨u,rfl⟩ := h.surj₂ z
      rw [G.comm₂] at hz
      have he : G.f₁ (lift x - v - B.d₂ u) = 0 := by
        rw [map_sub,map_sub,el,hz,sub_self]
      obtain ⟨a,ha⟩ := (h.exact₁ _).mp he
      apply (Submodule.Quotient.mk_eq_zero (LinearMap.range A.d₁)).mpr
      refine ⟨a,h.inj₀ ?_⟩
      change F.f₀ (A.d₁ a) = F.f₀ (bd x)
      rw [← F.comm₁,eb,ha,map_sub,map_sub,hv,B.sq,sub_zero,sub_zero]
  
  · intro x
    constructor
    · obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range A.d₁) x
      rw [F.induced₀_mk,Submodule.Quotient.mk_eq_zero]
      rintro ⟨b,hb⟩
      have hc : C.d₁ (G.f₁ b) = 0 := by rw [G.comm₁,hb,h.exact₀.apply_apply_eq_zero]
      let z := C.cls _ hc
      obtain ⟨p,hp⟩ := (C.cls_eq (s z).property hc).mp (ec z)
      obtain ⟨v,rfl⟩ := h.surj₂ p
      have hex : G.f₁ (lift z - b - B.d₂ v) = 0 := by
        rw [map_sub,map_sub,el,← G.comm₂,hp,sub_self]
      obtain ⟨w,hw⟩ := (h.exact₁ _).mp hex
      refine ⟨z,?_⟩
      change Submodule.Quotient.mk (p := LinearMap.range A.d₁) (bd z) =
        Submodule.Quotient.mk a
      rw [Submodule.Quotient.eq]
      refine ⟨w,h.inj₀ ?_⟩
      rw [← F.comm₁,hw,map_sub,map_sub,B.sq,sub_zero,hb,map_sub,eb]
    · rintro ⟨z,rfl⟩
      change F.induced₀ (Submodule.Quotient.mk (bd z)) = 0
      rw [F.induced₀_mk,Submodule.Quotient.mk_eq_zero]
      exact ⟨lift z,(eb z).symm⟩

/-- A noncanonical splitting over the Laurent field. -/
def split₁ (h : Short F G) :
    C.H₁ ≃ₗ[Coeff] (B.H₁ ⧸ LinearMap.range F.induced) × LinearMap.ker F.induced₀ := by
  let δ := h.connecting_exact.choose
  have hd : Function.Exact G.induced δ := h.connecting_exact.choose_spec.1
  have hf : Function.Exact δ F.induced₀ := h.connecting_exact.choose_spec.2
  let l : (B.H₁ ⧸ LinearMap.range F.induced) ≃ₗ[Coeff] LinearMap.ker δ :=
    ((Submodule.quotEquivOfEq _ _ h.exactness.linearMap_ker_eq.symm).trans
      G.induced.quotKerEquivRange).trans (LinearEquiv.ofEq _ _ hd.linearMap_ker_eq.symm)
  let r : (C.H₁ ⧸ LinearMap.ker δ) ≃ₗ[Coeff] LinearMap.ker F.induced₀ :=
    δ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hf.linearMap_ker_eq.symm)
  exact (Classical.choice (quotient_prod_linearEquiv (LinearMap.ker δ))).symm.trans
    ((LinearEquiv.prodComm Coeff _ _).trans (l.symm.prodCongr r))

theorem finite₁ [Module.Finite Coeff B.H₁] [Module.Finite Coeff A.H₀] :
    Module.Finite Coeff C.H₁ :=
  Module.Finite.equiv h.split₁.symm

variable {A' B' C' : Chain} {F' : Map A' B'} {G' : Map B' C'}

def congr₁ (h : Short F G) (h' : Short F' G')
    (a₁ : A.H₁ ≃ₗ[Coeff] A'.H₁) (b₁ : B.H₁ ≃ₗ[Coeff] B'.H₁)
    (a₀ : A.H₀ ≃ₗ[Coeff] A'.H₀) (b₀ : B.H₀ ≃ₗ[Coeff] B'.H₀)
    (comm₁ : ∀ z, b₁ (F.induced z) = F'.induced (a₁ z))
    (comm₀ : ∀ z, b₀ (F.induced₀ z) = F'.induced₀ (a₀ z)) :
    C.H₁ ≃ₗ[Coeff] C'.H₁ := by
  have e₁ : Submodule.map b₁.toLinearMap (LinearMap.range F.induced) =
      LinearMap.range F'.induced := by
    ext y
    constructor
    · rintro ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨a₁ x,(comm₁ x).symm⟩
    · rintro ⟨u,rfl⟩
      obtain ⟨x,rfl⟩ := a₁.surjective u
      exact ⟨_,⟨x,rfl⟩,comm₁ x⟩
  have e₀ : Submodule.map a₀.toLinearMap (LinearMap.ker F.induced₀) =
      LinearMap.ker F'.induced₀ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change F'.induced₀ (a₀ x) = 0
      rw [← comm₀,LinearMap.mem_ker.mp hx,map_zero]
    · intro hy
      obtain ⟨x,rfl⟩ := a₀.surjective y
      refine ⟨x,LinearMap.mem_ker.mpr (b₀.injective ?_),rfl⟩
      rw [comm₀,LinearMap.mem_ker.mp hy,map_zero]
  exact h.split₁.trans (((Submodule.Quotient.equiv _ _ b₁ e₁).prodCongr
    (a₀.ofSubmodules _ _ e₀)).trans h'.split₁.symm)

end
end WildKnot.MV.Short
