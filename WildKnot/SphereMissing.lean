module

public import WildKnot.EuclideanKnot

@[expose] public section

/-!
# A point off an embedded circle in the three-sphere

If the circle covered the sphere, a coordinate plane in a stereographic
chart would embed in the unit circle. Invariance of domain excludes this.
-/

namespace WildKnot.SphereMissing
open Set Topology Metric

local notation "S" => (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 : Type)

theorem exists_point
    (chart : ∀ p : S, {x : S // x ≠ p} ≃ₜ EuclideanSpace ℝ (Fin 3))
    (f : C(Circle,S)) (hf : IsEmbedding f) : (range f)ᶜ.Nonempty := by
  classical
  by_contra h
  have surj : Function.Surjective f := fun x => by_contra fun hx => h ⟨x,hx⟩
  let e := (chart (f 1)).symm
  let g : ℂ → S := fun z => (e (EuclideanKnot.coordinates (z,0))).val
  have cg : Continuous g := continuous_subtypeVal.comp (e.continuous.comp
    (EuclideanKnot.coordinates.continuous.comp (continuous_id.prodMk continuous_const)))
  have ig : Function.Injective g := by
    intro z w eq
    exact congrArg Prod.fst (EuclideanKnot.coordinates.injective (e.injective (Subtype.ext eq)))
  let u := Function.invFun f ∘ g
  have hu : f ∘ u = g := funext fun z => Function.invFun_eq (surj (g z))
  have cu : Continuous u := hf.isInducing.continuous_iff.mpr (hu.symm ▸ cg)
  have iu : Function.Injective u := by
    intro z w eq
    apply ig
    rw [← hu]
    exact congrArg f eq
  let v : ℂ → ℂ := fun z => (u z).val
  have cv : Continuous v := continuous_subtypeVal.comp cu
  have iv : Function.Injective v := fun _ _ eq => iu (Subtype.ext eq)
  have op := isOpen_univ.image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
    cv.continuousOn iv.injOn rfl
  have sub : v '' univ ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨z,_,rfl⟩
    exact (u z).property
  have empty := interior_maximal sub op
  rw [interior_sphere _ one_ne_zero] at empty
  exact empty (mem_image_of_mem v (mem_univ (0 : ℂ)))

end WildKnot.SphereMissing
