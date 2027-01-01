import Quadrisecants.ContactFreeCollar
import Quadrisecants.ContactFreeLift

/-! Filling a collar by a homotopy-equivalent region does not change
the fundamental group. -/

namespace Quadrisecants
open Set CategoryTheory GrpCat FundamentalGroup VanKampen
universe u v

namespace ContactFree

theorem bijective_square {A B : Type u} {C D : Type v}
    (a : A ≃ C) (b : B ≃ D) {f : A → B} {g : C → D}
    (comm : ∀ x, b (f x) = g (a x)) (hf : Function.Bijective f) :
    Function.Bijective g := by
  have eq : g = b ∘ f ∘ a.symm := by
    funext x
    exact (congrArg g (a.apply_symm_apply x).symm).trans (comm (a.symm x)).symm
  rw [eq]
  exact b.bijective.comp (hf.comp a.symm.bijective)

theorem bijective_pushout {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]
    {i : A →* B} {j : A →* C} {a : B →* D} {b : C →* D}
    (p : IsPushout (ofHom i) (ofHom j) (ofHom a) (ofHom b)) (hj : Function.Bijective j) :
    Function.Bijective a := by
  let e := MulEquiv.toGrpIso (X := GrpCat.of A) (Y := GrpCat.of C) (MulEquiv.ofBijective j hj)
  let _ : IsIso (ofHom a) := p.isIso_inl_of_isIso e.isIso_hom
  exact (asIso (ofHom a)).groupIsoToMulEquiv.bijective

theorem bijective_path {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) {x y : X} (p : Path x y)
    (hf : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.map f y) := by
  refine bijective_square (fundamentalGroupMulEquivOfPath p).toEquiv
    (fundamentalGroupMulEquivOfPath (p.map f.continuous)).toEquiv ?_ hf
  intro q
  let a : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk p)
  let b : FundamentalGroupoid.mk (f x) ≅ FundamentalGroupoid.mk (f y) :=
    (Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk (p.map f.continuous))
  have eq : (FundamentalGroupoid.map f).mapIso a = b := by
    apply Iso.ext
    rfl
  have h := (FundamentalGroupoid.map f).map_conj a q
  rw [eq] at h
  exact congrArg FundamentalGroup.fromArrow h.symm

variable {X : Type u} [TopologicalSpace X] {A B D : Set X}

def SameLoops (i : A ⊆ B) : Prop :=
  ∀ z : A, Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion i) z)

theorem SameLoops.refl (A : Set X) : SameLoops (Subset.refl A) := by
  intro z
  have eq : FundamentalGroup.map (ContinuousMap.inclusion (Subset.refl A)) z =
      MonoidHom.id (FundamentalGroup A z) := by
    apply MonoidHom.ext
    rintro ⟨p⟩
    induction p using Path.Homotopic.Quotient.ind
    rfl
  rw [eq]
  exact Function.bijective_id

theorem SameLoops.trans {i : A ⊆ B} {j : B ⊆ D} (hi : SameLoops i) (hj : SameLoops j) :
    SameLoops (i.trans j) := by
  intro z
  have eq : FundamentalGroup.map (ContinuousMap.inclusion (i.trans j)) z =
      (FundamentalGroup.map (ContinuousMap.inclusion j) (Set.inclusion i z)).comp
      (FundamentalGroup.map (ContinuousMap.inclusion i) z) := by
    apply MonoidHom.ext
    rintro ⟨p⟩
    induction p using Path.Homotopic.Quotient.ind
    rfl
  rw [eq]
  exact (hj _).comp (hi z)

theorem SameLoops.cancel {j : B ⊆ D} (hj : SameLoops j) (i : A ⊆ B) (z : A)
    (h : Adjoins (FundamentalGroup.map (ContinuousMap.inclusion (i.trans j)) z)) :
    Adjoins (FundamentalGroup.map (ContinuousMap.inclusion i) z) := by
  let d := MulEquiv.ofBijective _ (hj (Set.inclusion i z))
  refine Adjoins.of_square (MulEquiv.refl _) d.symm ?_ h
  intro g
  apply d.injective
  refine (d.apply_symm_apply _).trans ?_
  obtain ⟨p⟩ := g
  induction p using Path.Homotopic.Quotient.ind
  rfl

theorem SameLoops.collar {V : Set X} (C : CollarCover A V B)
    (s : A ∩ V ⊆ B ∩ V) (h : SameLoops s) : SameLoops C.sub := by
  obtain ⟨x,xa,xv⟩ := C.meet.nonempty
  let _ := isPathConnected_iff_pathConnectedSpace.mp C.left
  exact fun z => bijective_path _ (PathConnectedSpace.somePath _ z)
    (bijective_pushout (C.pushout xa xv) (h _))

end ContactFree
end Quadrisecants
