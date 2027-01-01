import Quadrisecants.VanKampenCollarSlice
import Quadrisecants.AbelianImage
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Pushing a partially deleted collar off its bottom

All removed points are at height zero. Raising each surviving point
to a fixed positive height gives a homotopy equivalence even for an
arbitrary deleted subset of the bottom.
-/

namespace Quadrisecants.EndCollar
open Set Trace unitInterval
open scoped ContinuousMap
noncomputable section

variable {P N X : Type*} [TopologicalSpace P] [TopologicalSpace N] [TopologicalSpace X]

/-- Every loop vanishing in the abelianization is already trivial. -/
def AbelianLoops (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∀ g : FundamentalGroup X x, Group.Abelianization.of g = 1 → g = 1

theorem AbelianLoops.image (h : AbelianLoops X) (f : C(X,N)) : AbelianImage f := by
  intro x g hg
  rw [h x g hg, map_one]

theorem AbelianLoops.of_equiv (h : AbelianLoops P) (e : X ≃ₕ P) : AbelianLoops X := by
  intro x g hg
  let f := VanKampen.induced e x
  apply f.injective
  rw [map_one]
  apply h
  let b := Group.Abelianization.of.comp f.toMonoidHom
  change b g = 1
  rw [← Group.Abelianization.lift_apply_of b g,hg,map_one]

theorem disk [ContractibleSpace P] : AbelianLoops P := fun _ _ _ => Subsingleton.elim _ _

theorem circle : AbelianLoops (AddCircle (1:ℝ)) := by
  let _ : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
  intro x g hg
  let f := AddCircle.windingNumberIso x
  apply f.injective
  rw [map_one]
  change f.toMonoidHom g = 1
  rw [← Group.Abelianization.lift_apply_of f.toMonoidHom g,hg,map_one]

theorem annulus : AbelianLoops (AddCircle (1:ℝ) × I) := by
  let _ : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0,le_rfl,zero_le_one⟩
  exact circle.of_equiv (VanKampen.includeSlice _ (0:I)).symm

def SectionShape (P : Type*) [TopologicalSpace P] : Prop :=
  ContractibleSpace P ∨ Nonempty (P ≃ₜ AddCircle (1:ℝ) × I)

theorem SectionShape.abelian (h : SectionShape P) : AbelianLoops P := by
  rcases h with con | ann
  · exact disk
  exact annulus.of_equiv ann.some.toHomotopyEquiv

def slab (c : C(P × I,N)) (Λ : Set N) (h : I) : Set (P × I) :=
  {q | q.2 ≤ h ∧ c q ∉ Λ}

variable {c : C(P × I,N)} {Λ : Set N} {h : I}

def push (free : ∀ q : P × I, 0 < q.2 → c q ∉ Λ) (hh : 0 < h) :
    ↥(slab c Λ h) ≃ₕ P where
  toFun := ⟨fun q => q.val.1,continuous_subtype_val.fst⟩
  invFun := ⟨fun p => ⟨(p,h),le_rfl,free _ hh⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  right_inv := .refl _
  left_inv := by
    apply ContinuousMap.Homotopic.symm
    have mem (q : I × ↥(slab c Λ h)) :
        (q.2.val.1,max q.2.val.2 (min q.1 h)) ∈ slab c Λ h := by
      refine ⟨max_le q.2.property.1 (min_le_right _ _),?_⟩
      rcases eq_or_lt_of_le (show 0 ≤ q.1 from nonneg') with ht | ht
      · rw [← ht,min_eq_left nonneg',max_eq_left nonneg']
        exact q.2.property.2
      exact free _ ((lt_min ht hh).trans_le (le_max_right _ _))
    refine ⟨{
      toFun := fun q => ⟨(q.2.val.1,max q.2.val.2 (min q.1 h)),mem q⟩
      continuous_toFun := (continuous_snd.subtype_val.fst.prodMk
        (continuous_snd.subtype_val.snd.max (continuous_fst.min continuous_const))).subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · exact fun q => Subtype.ext (Prod.ext rfl
        ((congrArg (max q.val.2) (min_eq_left nonneg')).trans (max_eq_left nonneg')))
    · exact fun q => Subtype.ext (Prod.ext rfl
        ((congrArg (max q.val.2) (min_eq_right le_one')).trans (max_eq_right q.property.1)))

theorem slab_abelian (shape : SectionShape P)
    (free : ∀ q : P × I, 0 < q.2 → c q ∉ Λ) (hh : 0 < h) :
    AbelianLoops ↥(slab c Λ h) :=
  shape.abelian.of_equiv (push free hh)

end
end Quadrisecants.EndCollar
