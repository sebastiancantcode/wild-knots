module

public import WildKnot.CutComparisonPathInclusion
public import WildKnot.EnergyBoundaries

@[expose] public section

/-!
# Subdivision operators in path coordinates

Subdivision fixes vertices, with zero homotopy in degree zero. In particular
each individual edge admits its own depth of subdivision relative to both
endpoints, even before imposing the cycle condition.
-/

namespace WildKnot.Energy.Adaptive
noncomputable section
open PathBar
open WildKnot.Singular.PathModel
open WildKnot.Singular.PathModel.Pullback
open WildKnot.Singular

variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) (r : ℕ)

theorem sd_point : Affine.sd 1 = Affine.whole 1 := by
  have single (q : Param 1 1) : q = Param.identity 1 := by
    apply Param.ext
    funext u i
    have := q.mass u
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simpa [mass,Param.identity] using this
  unfold Affine.whole
  rw [Affine.sd,Affine.alt_apply,Fin.sum_univ_one,Fin.val_zero,pow_zero,one_smul,
    Affine.sd,Affine.whole,Affine.push_e,Affine.cone_e]
  exact congrArg Affine.e (single _)

theorem hom_point : Affine.hom 1 = 0 := by
  rw [Affine.hom,sd_point,sub_self,Affine.hom,map_zero,sub_zero,map_zero]

def sd₁ : (Arrow X →₀ Coeff) →ₗ[Coeff] (Arrow X →₀ Coeff) :=
  Pullback.arrows.toLinearMap.comp ((Pullback.sd p angleRoutes (character r) 1).comp
    Pullback.arrows.symm.toLinearMap)

def sd₂ : (C(Δ,X) →₀ Coeff) →ₗ[Coeff] (C(Δ,X) →₀ Coeff) :=
  Pullback.triangles.toLinearMap.comp ((Pullback.sd p angleRoutes (character r) 2).comp
    Pullback.triangles.symm.toLinearMap)

def H₁ : (Arrow X →₀ Coeff) →ₗ[Coeff] (C(Δ,X) →₀ Coeff) :=
  Pullback.triangles.toLinearMap.comp ((Pullback.hom p angleRoutes (character r) 1).comp
    Pullback.arrows.symm.toLinearMap)

theorem sd₁_apply (x : Pullback.T X 1) :
    sd₁ p r (Pullback.arrows x) = Pullback.arrows (Pullback.sd p angleRoutes (character r) 1 x) := by
  simp [sd₁]

theorem sd₂_apply (x : Pullback.T X 2) :
    sd₂ p r (Pullback.triangles x) =
      Pullback.triangles (Pullback.sd p angleRoutes (character r) 2 x) := by
  simp [sd₂]

theorem H₁_apply (x : Pullback.T X 1) :
    H₁ p r (Pullback.arrows x) = Pullback.triangles (Pullback.hom p angleRoutes (character r) 1 x) := by
  simp [H₁]

theorem prism (x : Arrow X →₀ Coeff) :
    Total.faceBd p angleRoutes (character r) (H₁ p r x) = x - sd₁ p r x := by
  obtain ⟨y,rfl⟩ := Pullback.arrows.surjective x
  rw [sd₁_apply,H₁_apply,← Pullback.d₂_comm,← map_sub]
  apply congrArg Pullback.arrows
  have h := Pullback.d_hom p angleRoutes (character r) y
  have hz : Pullback.hom p angleRoutes (character r) 0 = 0 := by
    rw [Pullback.hom,hom_point,map_zero]
  rwa [hz,LinearMap.zero_apply,add_zero] at h

theorem chain (x : C(Δ,X) →₀ Coeff) :
    Total.faceBd p angleRoutes (character r) (sd₂ p r x) =
      sd₁ p r (Total.faceBd p angleRoutes (character r) x) := by
  obtain ⟨y,rfl⟩ := Pullback.triangles.surjective x
  rw [sd₂_apply,← Pullback.d₂_comm,← Pullback.d₂_comm,sd₁_apply,Pullback.d_sd]

end
end WildKnot.Energy.Adaptive
