import Quadrisecants.VanKampenCut
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Cutting a subspace along an open collar

Keep the first open set A unchanged. Enlarge the outside by an open
collar V. Taking preimages in the ambient complement T and transporting
the pushout back gives the actual inclusions of A, T ∩ V and A ∩ V.
-/

namespace Quadrisecants.VanKampen
open Set CategoryTheory GrpCat
open scoped ContinuousMap
noncomputable section

universe u

def induced {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₕ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

theorem induced_hom {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) :
    (induced e x).toMonoidHom = FundamentalGroup.map e.toFun x := rfl

variable {X : Type u} [TopologicalSpace X] {T A V : Set X} {x : X}

/-- The two ambient sets are open in X. The right-hand set is
intersected with T in the pushout. -/
structure CollarCover (A V T : Set X) : Prop where
  openA : IsOpen A
  openV : IsOpen V
  sub : A ⊆ T
  cover : T ⊆ A ∪ V
  left : IsPathConnected A
  right : IsPathConnected (T ∩ V)
  meet : IsPathConnected (A ∩ V)

namespace CollarCover

private def lift {S : Set X} {U : Set T} (le : S ⊆ T) (e : ∀ t : T, t ∈ U ↔ t.val ∈ S) :
    S ≃ₜ U where
  toFun s := ⟨⟨s, le s.property⟩, (e _).2 s.property⟩
  invFun u := ⟨u.val.val, (e _).1 u.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

private theorem connected {S : Set X} {U : Set T} (e : S ≃ₜ U)
    (h : IsPathConnected S) : IsPathConnected U := by
  have := isPathConnected_iff_pathConnectedSpace.mp h
  exact isPathConnected_iff_pathConnectedSpace.mpr e.pathConnectedSpace

variable (C : CollarCover A V T) (xa : x ∈ A) (xv : x ∈ V)

abbrev a (T A : Set X) := (Subtype.val : T → X) ⁻¹' A

def inLeft (C : CollarCover A V T) : A ≃ₜ a T A := lift C.sub (fun _ => Iff.rfl)

def inRight (T V : Set X) : ↥(T ∩ V) ≃ₜ a T V :=
  lift inter_subset_left (fun t => ⟨fun h => ⟨t.property,h⟩, fun h => h.2⟩)

def inMeet (C : CollarCover A V T) : ↥(A ∩ V) ≃ₜ ↥(a T A ∩ a T V) :=
  lift (inter_subset_left.trans C.sub) (fun _ => Iff.rfl)

def cut (C : CollarCover A V T) (xa : x ∈ A) (xv : x ∈ V) : Cut (FundamentalGroup A ⟨x, xa⟩) (⟨x, C.sub xa⟩ : T) where
  A := a T A
  B := a T V
  cover := by
    rw [(C.openA.preimage continuous_subtype_val).interior_eq,
      (C.openV.preimage continuous_subtype_val).interior_eq]
    exact eq_univ_of_forall fun p => C.cover p.property
  left := connected C.inLeft C.left
  right := connected (inRight T V) C.right
  meet := connected C.inMeet C.meet
  xa := xa
  xb := xv
  inside := induced C.inLeft.toHomotopyEquiv ⟨x,xa⟩

theorem cut_inclusion :
    (C.cut xa xv).inclusion = FundamentalGroup.map (ContinuousMap.inclusion C.sub) ⟨x,xa⟩ := by
  apply MonoidHom.ext
  rintro ⟨g⟩
  induction g using Path.Homotopic.Quotient.ind
  rfl

abbrev point : ↥(A ∩ V) := ⟨x,xa,xv⟩
abbrev pointRight : ↥(T ∩ V) := ⟨x,C.sub xa,xv⟩

def overlapEquiv : FundamentalGroup ↥(A ∩ V) (point xa xv) ≃* (C.cut xa xv).overlap :=
  induced C.inMeet.toHomotopyEquiv (point xa xv)

/-- Van Kampen in the original ambient coordinates, without any
iterated subtypes in the four group carriers. -/
theorem pushout :
    IsPushout
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left) (point xa xv)))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion
        (show A ∩ V ⊆ T ∩ V from fun _ hz => ⟨C.sub hz.1,hz.2⟩)) (point xa xv)))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion C.sub) ⟨x,xa⟩))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        (C.pointRight xa xv))) := by
  let right : FundamentalGroup ↥(T ∩ V) (C.pointRight xa xv) ≃* (C.cut xa xv).outside :=
    induced (inRight T V).toHomotopyEquiv (C.pointRight xa xv)
  apply (C.cut xa xv).pushout.of_iso' (MulEquiv.toGrpIso (C.overlapEquiv xa xv))
    (Iso.refl _) (MulEquiv.toGrpIso right) (Iso.refl _)
  · apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro g
    change (C.cut xa xv).surface (C.overlapEquiv xa xv g) = _
    apply (C.cut xa xv).inside.injective
    refine ((C.cut xa xv).inside.apply_symm_apply _).trans ?_
    obtain ⟨g⟩ := g
    induction g using Path.Homotopic.Quotient.ind
    rfl
  · apply GrpCat.ext
    rintro ⟨g⟩
    induction g using Path.Homotopic.Quotient.ind
    rfl
  · exact GrpCat.hom_ext (C.cut_inclusion xa xv)
  · apply GrpCat.ext
    rintro ⟨g⟩
    induction g using Path.Homotopic.Quotient.ind
    rfl

end CollarCover
end
end Quadrisecants.VanKampen
