import Quadrisecants.HeightRows

/-!
# An infinite cyclic local image

The homomorphism to the integers identifies the subgroup image with
the integers. The rank bound is imposed only after augmentation.
-/

namespace Quadrisecants.LocalImage

open Rank Projective SupportDrop

variable {k G H J : Type*} [Field k] [Group G] [Group H]

theorem onto_of_unit (l : H →* Multiplicative ℤ) (A : Subgroup H)
    (p : H) (hp : p ∈ A) (h : (l p).toAdd = 1) :
    Function.Surjective (l.comp A.subtype) := by
  intro m
  refine ⟨⟨p ^ m.toAdd, A.zpow_mem hp _⟩, ?_⟩
  change l (p ^ m.toAdd) = m
  rw [map_zpow]
  apply Multiplicative.toAdd.injective
  simp [h]

/-- When the augmented classes have common kernel of dimension at most
one and the local image contains an element of height one, the height
restricts to an isomorphism of the local image with the integers. -/
theorem cyclic_image (hi : LocallyIndicable H) (φ : G →* H)
    (l : H →* Multiplicative ℤ)
    (hlift : LiftsModuloPrincipal ((MonoidAlgebra.of k H).comp φ))
    (A : Subgroup G) (f : J → G → MonoidAlgebra k H)
    (hf : ∀ j, Crossed ((MonoidAlgebra.of k H).comp φ) (f j))
    (hA : ∀ j, ∃ n : MonoidAlgebra k H, ∀ a ∈ A,
      f j a = principal ((MonoidAlgebra.of k H).comp φ) n a)
    (hr : Module.rank k (LinearMap.pi (fun j =>
      augmentedForm (augmentation (k := k) (P := H)).toRingHom
        (augmentation_action φ) (hf j))).ker ≤ 1)
    (ha : ∃ a ∈ A, (l (φ a)).toAdd = 1) :
    Function.Bijective (l.comp (A.map φ).subtype) := by
  obtain ⟨a,hmem,ha⟩ := ha
  have onto := onto_of_unit l (A.map φ) (φ a) (Subgroup.mem_map.mpr ⟨a,hmem,rfl⟩) ha
  have hl : Function.Surjective l := by
    intro m
    obtain ⟨x,hx⟩ := onto m
    exact ⟨x,hx⟩
  choose n hn using hA
  obtain ⟨σ,hs⟩ := exists_section hlift
  let ρ := (MonoidAlgebra.of k H).comp φ
  let U := adjoinedForms σ f hf n
  let z := fun g => σ (d ρ g)
  have van : ∀ g ∈ A, ∀ j, U j (z g) = 0 :=
    fun g hg => adjoinedForms_vanish hs f hf n g (fun j => hn j g hg)
  have inj : Set.InjOn (fun h => (l h).toAdd) (A.map φ : Set H) := by
    refine height_injective A φ (MonoidAlgebra.of k H) (MonoidAlgebra.of_injective (R := k))
      (fun h => (l h).toAdd) (fun p q => by simp)
      (heightZero k _) (of_mem_heightZero k _) z (freeBoundary ρ)
      (freeBoundary_section hs) U van ?_
    refine height_test hi l hl U (freeBoundary ρ) (z a) ?_
      (unit_height_boundary l φ hs a ha) ?_
    · intro i
      rw [freeBoundary_single, map_sub, map_one]
      exact sub_eq_zero.mpr (augmentation_action φ i)
    · exact adjoined_line (augmentation_action φ) hs f hf n a (fun j => hn j a hmem)
        (fun g => ((l (φ g)).toAdd : k)) (by intros; simp) (by rw [ha]; simp) hr
  exact ⟨fun x y he => Subtype.ext (inj x.property y.property
    (congrArg Multiplicative.toAdd he)), onto⟩

end Quadrisecants.LocalImage

