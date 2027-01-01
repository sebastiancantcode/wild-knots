import Quadrisecants.ContactFreeOps
import Quadrisecants.VanKampenCollar
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Transport of free factors along changes of coordinates, paths and collars. -/

namespace Quadrisecants
open Set CategoryTheory GrpCat FundamentalGroup VanKampen
open scoped ContinuousMap
universe u

namespace ContactFree.Adjoins

theorem of_pushout {A B C D : Type u} [Group A] [Group B] [Group C] [Group D]
    {i : A →* B} {j : A →* C} {a : B →* D} {b : C →* D}
    (p : IsPushout (ofHom i) (ofHom j) (ofHom a) (ofHom b)) (hj : Adjoins j) :
    Adjoins a := by
  refine of_gluing (CutLabels.agree_of_isPushout p) ?_ hj
  intro H _ f g e
  obtain ⟨w,hl,hr⟩ := CutLabels.glue_homs_of_isPushout p f g e
  refine ⟨w,⟨hl,hr⟩,?_⟩
  rintro d ⟨hd,hb⟩
  have eq : ofHom d = ofHom w :=
    p.hom_ext (GrpCat.hom_ext (hd.trans hl.symm)) (GrpCat.hom_ext (hb.trans hr.symm))
  exact congrArg GrpCat.Hom.hom eq

theorem of_cyclic {A B : Type u} [Group A] [Group B] [Subsingleton A]
    (j : A →* B) (e : B ≃* Multiplicative ℤ) : Adjoins j := by
  let b := e.symm (Multiplicative.ofAdd 1)
  refine ⟨PUnit,fun _ => b,?_⟩
  intro H _ f g
  let h : B →* H :=
    { toFun := fun x => (g PUnit.unit) ^ (e x).toAdd
      map_one' := by simp
      map_mul' := by intro x y; simp [zpow_add] }
  refine ⟨h,⟨?_,?_⟩,?_⟩
  · apply MonoidHom.ext
    intro x
    rw [Subsingleton.elim x 1,map_one,map_one]
  · intro x
    cases x
    change g PUnit.unit ^ (e (e.symm (Multiplicative.ofAdd 1))).toAdd = _
    simp
  · rintro F ⟨_,hF⟩
    apply MonoidHom.ext
    intro x
    have eq : b ^ (e x).toAdd = x := by
      apply e.injective
      rw [map_zpow,show e b = _ from e.apply_symm_apply _]
      apply Multiplicative.toAdd.injective
      simp
    exact (congrArg F eq.symm).trans ((map_zpow F _ _).trans
      (congrArg (fun z => z ^ (e x).toAdd) (hF PUnit.unit)))

variable {X Y U V : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace U] [TopologicalSpace V]

theorem of_homotopyEquiv (e : X ≃ₕ Y) (x : X) :
    Adjoins (FundamentalGroup.map e.toFun x) :=
  of_bijective (induced e x).bijective

theorem map_comp {f : C(X,Y)} {g : C(Y,U)} {x : X}
    (hg : Adjoins (FundamentalGroup.map g (f x))) (hf : Adjoins (FundamentalGroup.map f x)) :
    Adjoins (FundamentalGroup.map (g.comp f) x) := by
  have e : FundamentalGroup.map (g.comp f) x =
      (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) := by
    apply MonoidHom.ext
    rintro ⟨p⟩
    induction p using Path.Homotopic.Quotient.ind
    rfl
  rw [e]
  exact hg.comp hf

theorem of_homeo (f : C(X,Y)) (g : C(U,V)) (e : X ≃ₜ U) (d : Y ≃ₜ V)
    (h : ∀ x, d (f x) = g (e x)) (x : X) (hf : Adjoins (FundamentalGroup.map f x)) :
    Adjoins (FundamentalGroup.map g (e x)) := by
  have eq : g = (d.toHomotopyEquiv.toFun.comp f).comp e.symm.toHomotopyEquiv.toFun := by
    apply ContinuousMap.ext
    intro z
    exact (congrArg g (e.apply_symm_apply z).symm).trans (h (e.symm z)).symm
  rw [eq]
  apply map_comp _ (of_homotopyEquiv _ _)
  change Adjoins (FundamentalGroup.map _ (e.symm (e x)))
  rw [e.symm_apply_apply]
  exact map_comp (of_homotopyEquiv _ _) hf

theorem of_path (f : C(X,Y)) {x y : X} (p : Path x y)
    (hf : Adjoins (FundamentalGroup.map f x)) : Adjoins (FundamentalGroup.map f y) := by
  refine of_square (fundamentalGroupMulEquivOfPath p)
    (fundamentalGroupMulEquivOfPath (p.map f.continuous)) ?_ hf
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

end ContactFree.Adjoins

namespace VanKampen.CollarCover
open ContactFree
variable {X : Type u} [TopologicalSpace X] {A V T : Set X} {x : X}

theorem adjoins_of_right (C : CollarCover A V T) (xa : x ∈ A) (xv : x ∈ V)
    (h : Adjoins (FundamentalGroup.map (ContinuousMap.inclusion
      (show A ∩ V ⊆ T ∩ V from fun _ hz => ⟨C.sub hz.1,hz.2⟩)) (point xa xv))) (z : A) :
    Adjoins (FundamentalGroup.map (ContinuousMap.inclusion C.sub) z) := by
  let _ := isPathConnected_iff_pathConnectedSpace.mp C.left
  exact Adjoins.of_path _ (PathConnectedSpace.somePath _ z)
    (Adjoins.of_pushout (C.pushout xa xv) h)

theorem adjoins (C : CollarCover A V T) (xa : x ∈ A) (xv : x ∈ V)
    [ContractibleSpace ↥(A ∩ V)]
    (e : FundamentalGroup ↥(T ∩ V) (C.pointRight xa xv) ≃* Multiplicative ℤ)
    (z : A) : Adjoins (FundamentalGroup.map (ContinuousMap.inclusion C.sub) z) :=
  C.adjoins_of_right xa xv (Adjoins.of_cyclic _ e) z

end VanKampen.CollarCover
end Quadrisecants
