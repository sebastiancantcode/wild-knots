module

public import WildKnot.BoundedNerve

@[expose] public section

/-!
# A rank bound with nonvanishing zeroth homology

The connecting homomorphism controls the cokernel of the gluing map by
the zeroth homology of the overlap. This allows a finite bound on that
group in place of a vanishing condition.
-/

namespace WildKnot.MV.Short
open Module
noncomputable section
variable {A B C : Chain} {F : Map A B} {G : Map B C} (h : Short F G)
include h

/-- Lift a representative of a class to a chain in the two pieces and
take the class of its boundary in the overlap. -/
theorem connecting :
    ∃ δ : C.H₁ →ₗ[Coeff] A.H₀, Function.Exact G.induced δ := by
  obtain ⟨s,hs⟩ := C.boundaries.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  obtain ⟨t,ht⟩ := G.f₁.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.surj₁)
  obtain ⟨q,hq⟩ := F.f₀.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr h.inj₀)
  let lift := t.comp (C.cycles.subtype.comp s)
  let bd := q.comp (B.d₁.comp lift)
  let δ := (LinearMap.range A.d₁).mkQ.comp bd
  refine ⟨δ,?_⟩
  intro x
  have el : G.f₁ (lift x) = (s x).val := DFunLike.congr_fun ht (s x).val
  have ec : C.cls (s x).val (s x).property = x := DFunLike.congr_fun hs x
  have eb : F.f₀ (bd x) = B.d₁ (lift x) := by
    have hz : G.f₀ (B.d₁ (lift x)) = 0 := by
      rw [← G.comm₁,el]
      exact (s x).property
    obtain ⟨v,hv⟩ := (h.exact₀ _).mp hz
    change F.f₀ (q (B.d₁ (lift x))) = _
    rw [← hv,show q (F.f₀ v) = v from DFunLike.congr_fun hq v]
  constructor
  · intro hz
    obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero (LinearMap.range A.d₁)).mp
      (show (LinearMap.range A.d₁).mkQ (bd x) = 0 from hz)
    have hc : B.d₁ (lift x - F.f₁ u) = 0 := by
      rw [map_sub,F.comm₁,hu,eb,sub_self]
    refine ⟨B.cls _ hc,?_⟩
    rw [G.induced_cls]
    refine Eq.trans ?_ ec
    apply (C.cls_eq _ _).mpr
    exact ⟨0,by rw [map_sub,h.exact₁.apply_apply_eq_zero,sub_zero,el,sub_self,map_zero]⟩
  · rintro ⟨y,hy⟩
    obtain ⟨v,hv,rfl⟩ := B.represent y
    rw [G.induced_cls] at hy
    obtain ⟨z,hz⟩ := (C.cls_eq _ _).mp (ec.trans hy.symm)
    obtain ⟨u,rfl⟩ := h.surj₂ z
    rw [G.comm₂] at hz
    have he : G.f₁ (lift x - v - B.d₂ u) = 0 := by
      rw [map_sub,map_sub,el,hz,sub_self]
    obtain ⟨a,ha⟩ := (h.exact₁ _).mp he
    apply (Submodule.Quotient.mk_eq_zero (LinearMap.range A.d₁)).mpr
    refine ⟨a,h.inj₀ ?_⟩
    change F.f₀ (A.d₁ a) = F.f₀ (bd x)
    rw [← F.comm₁,eb,ha,map_sub,map_sub,hv,B.sq,sub_zero,sub_zero]

/-- The two parts of the exact segment give bounds on both sides, without
surjectivity of the gluing map. -/
theorem rank_bounds [Module.Finite Coeff A.H₀] [Module.Finite Coeff A.H₁]
    [Module.Finite Coeff C.H₁] :
    Module.Finite Coeff B.H₁ ∧
    finrank Coeff B.H₁ ≤ finrank Coeff C.H₁ + finrank Coeff A.H₁ ∧
    finrank Coeff C.H₁ ≤ finrank Coeff B.H₁ + finrank Coeff A.H₀ := by
  have hex : Function.Exact F.induced G.induced.rangeRestrict := by
    intro x
    rw [← h.exactness x]
    exact ⟨fun he => congrArg Subtype.val he, fun he => Subtype.ext he⟩
  have hf : Module.Finite Coeff B.H₁ := Module.Finite.of_exact hex
    (LinearMap.range_eq_top.mp G.induced.range_rangeRestrict)
  obtain ⟨δ,hd⟩ := h.connecting
  refine ⟨hf,?_,?_⟩
  · rw [← G.induced.finrank_range_add_finrank_ker,h.exactness.linearMap_ker_eq]
    exact Nat.add_le_add (Submodule.finrank_le _) F.induced.finrank_range_le
  · rw [← δ.finrank_range_add_finrank_ker,hd.linearMap_ker_eq,add_comm]
    exact Nat.add_le_add G.induced.finrank_range_le (Submodule.finrank_le _)

end
end WildKnot.MV.Short
