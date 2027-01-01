import Quadrisecants.VanKampenCollar

/-!
# Replacing the overlap by a slice of the collar

For any product chart of the overlap, fix a height in its contractible
second factor. The maps from the group of the first factor are induced
by pushing it into the collar at that height. Both other maps remain
the original inclusions.
-/

namespace Quadrisecants.VanKampen
open Set CategoryTheory GrpCat
open scoped ContinuousMap
noncomputable section

universe u

variable {X Z : Type u} {J : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [TopologicalSpace J] [ContractibleSpace J] {A T V : Set X}

/-- The equivalence uses the specified height, so its induced maps
preserve the given basepoint without any conjugation. -/
def includeSlice (Z : Type*) [TopologicalSpace Z] (t : J) : Z ≃ₕ Z × J where
  toFun := ⟨fun z => (z,t), continuous_id.prodMk continuous_const⟩
  invFun := ContinuousMap.fst
  left_inv := .refl _
  right_inv := by
    obtain ⟨a, h⟩ := id_nullhomotopic J
    have eq : (ContinuousMap.const J t).Homotopic (ContinuousMap.id J) :=
      (ContinuousMap.homotopic_const_iff.mpr (show Joined t a from
        ⟨PathConnectedSpace.somePath t a⟩)).trans h.symm
    exact (ContinuousMap.Homotopic.refl (ContinuousMap.id Z)).prodMap eq

abbrev Height := ↥(Ioo (0 : ℝ) 1)

instance : ContractibleSpace Height :=
  (convex_Ioo (0 : ℝ) 1).contractibleSpace (nonempty_Ioo.mpr zero_lt_one)

namespace CollarCover
variable (C : CollarCover A V T) (e : ↥(A ∩ V) ≃ₜ Z × J) (t : J) (z : Z)

def slice : Z ≃ₕ ↥(A ∩ V) :=
  (includeSlice Z t).trans e.symm.toHomotopyEquiv

def toInside : C(Z, A) :=
  (ContinuousMap.inclusion inter_subset_left).comp (slice e t).toFun

def toOutside (C : CollarCover A V T) : C(Z, ↥(T ∩ V)) :=
  (ContinuousMap.inclusion (show A ∩ V ⊆ T ∩ V from fun _ h => ⟨C.sub h.1,h.2⟩)).comp
    (slice e t).toFun

theorem pushout_slice :
    IsPushout (ofHom (FundamentalGroup.map (toInside e t) z))
      (ofHom (FundamentalGroup.map (C.toOutside e t) z))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion C.sub) (toInside e t z)))
      (ofHom (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
        (C.toOutside e t z))) := by
  let p := slice e t z
  have h := C.pushout p.property.1 p.property.2
  apply h.of_iso' (MulEquiv.toGrpIso (induced (slice e t) z)) (Iso.refl _) (Iso.refl _)
    (Iso.refl _)
  · apply GrpCat.ext
    rintro ⟨g⟩
    induction g using Path.Homotopic.Quotient.ind
    rfl
  · apply GrpCat.ext
    rintro ⟨g⟩
    induction g using Path.Homotopic.Quotient.ind
    rfl
  · rfl
  · rfl

/-- Transfer finite generation from the surface group to the group
of the overlap in the original cover. -/
theorem overlap_fg (h : Group.FG (FundamentalGroup Z z)) :
    Group.FG (C.cut (slice e t z).property.1 (slice e t z).property.2).overlap := by
  let p := slice e t z
  let iso := (induced (slice e t) z).trans (C.overlapEquiv p.property.1 p.property.2)
  exact Group.fg_of_surjective (hG := h) (f := iso.toMonoidHom) iso.surjective

end CollarCover
end
end Quadrisecants.VanKampen
