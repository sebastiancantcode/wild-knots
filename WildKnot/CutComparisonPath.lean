module

public import WildKnot.SingularTwistedHomology
public import WildKnot.PathBarHomotopy

@[expose] public section

/-!
# Subdivision for coefficients pulled back to a total space

Pullback chains use the same affine subdivision and prism as singular chains.
Transport is computed after projection to the base, so the total space need
not be path connected and no routes in that space need to be chosen.
-/

namespace WildKnot.Singular.PathModel.Pullback
noncomputable section
open PathBar

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {k m n : ℕ}
  (π : C(Y,X)) (R : Routes x₀) (χ : Loops x₀ →* Coeff)

abbrev T (Y : Type) [TopologicalSpace Y] (n : ℕ) := S Y (n+1) →₀ Coeff

def basis (φ : S Y (n+1)) : T Y n := Finsupp.single φ 1

def act (p : Param (m+1) (n+1)) : T Y m →ₗ[Coeff] T Y n :=
  Finsupp.linearCombination Coeff fun φ =>
    χ (route R (π.comp φ) (affine p (vertex n))) • basis (φ.comp (affine p))

theorem act_basis (p : Param (m+1) (n+1)) (φ : S Y (m+1)) :
    act π R χ p (basis φ) = χ (route R (π.comp φ) (affine p (vertex n))) •
      basis (φ.comp (affine p)) := by
  simp [act,basis]

theorem act_comp (p : Param (k+1) (m+1)) (q : Param (m+1) (n+1)) :
    act π R χ (p.comp q) = (act π R χ q).comp (act π R χ p) := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single φ a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    apply congrArg (a • ·)
    change act π R χ _ (basis φ) = act π R χ q (act π R χ p (basis φ))
    rw [act_basis,act_basis,map_smul,act_basis,show affine (p.comp q) (vertex n) =
      affine p (affine q (vertex n)) from rfl,route_comp,map_mul,mul_smul]
    rfl

theorem act_identity (n : ℕ) : act π R χ (Param.identity (n+1)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single φ a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    apply congrArg (a • ·)
    change act π R χ _ (basis φ) = basis φ
    rw [act_basis,show affine (Param.identity (n+1)) (vertex n) = vertex n from rfl,
      route_vertex,map_one,one_smul]
    rfl

def realize : Affine.C (m+1) (n+1) →ₗ[ℚ] (T Y m →ₗ[Coeff] T Y n) :=
  Finsupp.linearCombination ℚ (act π R χ)

theorem realize_e (p : Param (m+1) (n+1)) :
    realize π R χ (Affine.e p) = act π R χ p := by simp [realize,Affine.e]

def d (n : ℕ) : T Y (n+1) →ₗ[Coeff] T Y n :=
  ∑ i : Fin (n+2), (-1 : ℚ)^i.val • act π R χ (Param.faceIn i)

theorem d_apply (x : T Y (n+1)) :
    d π R χ n x = ∑ i : Fin (n+2), (-1 : ℚ)^i.val • act π R χ (Param.faceIn i) x := by
  simp [d,LinearMap.sum_apply]

theorem realize_d (p : Affine.C (m+1) (n+2)) (x : T Y m) :
    d π R χ n (realize π R χ p x) = realize π R χ (Affine.d (n+1) p) x := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | single p a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.map_smul_of_tower]
    apply congrArg (a • ·)
    change d π R χ n (realize π R χ (Affine.e p) x) = realize π R χ (Affine.d _ (Affine.e p)) x
    rw [realize_e,d_apply,Affine.d_e,map_sum]
    simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,realize_e,Param.face,act_comp,
      LinearMap.comp_apply]

theorem realize_push (i : Fin (m+2)) (p : Affine.C (m+1) (n+1)) (x : T Y (m+1)) :
    realize π R χ (Affine.push (Param.faceIn i) _ p) x =
      realize π R χ p (act π R χ (Param.faceIn i) x) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | single p a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply]
    apply congrArg (a • ·)
    change realize π R χ (Affine.push _ _ (Affine.e p)) x =
      realize π R χ (Affine.e p) (act π R χ _ x)
    rw [Affine.push_e,realize_e,realize_e,act_comp,LinearMap.comp_apply]

theorem realize_alt (p : Affine.C (m+1) (n+1)) (x : T Y (m+1)) :
    realize π R χ (Affine.alt (m+1) p) x = realize π R χ p (d π R χ m x) := by
  rw [Affine.alt_apply,d_apply]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,realize_push,
    LinearMap.map_smul_of_tower]

def sd (n : ℕ) : T Y n →ₗ[Coeff] T Y n := realize π R χ (Affine.sd (n+1))
def hom (n : ℕ) : T Y n →ₗ[Coeff] T Y (n+1) := realize π R χ (Affine.hom (n+1))

theorem d_sd (x : T Y (n+1)) : d π R χ n (sd π R χ (n+1) x) = sd π R χ n (d π R χ n x) := by
  rw [sd,sd,realize_d,Affine.d_sd,realize_alt]

theorem d_hom (x : T Y (n+1)) :
    d π R χ (n+1) (hom π R χ (n+1) x) + hom π R χ n (d π R χ n x) = x - sd π R χ (n+1) x := by
  rw [hom,hom,sd,realize_d,← realize_alt,← LinearMap.add_apply,← map_add,Affine.d_hom,
    map_sub,Affine.whole,realize_e,act_identity,LinearMap.sub_apply,LinearMap.id_apply]

theorem d_hom_zero (x : T Y 0) :
    d π R χ 0 (hom π R χ 0 x) = x - sd π R χ 0 x := by
  have he := Affine.d_hom 0
  rw [show Affine.hom 0 = 0 from rfl,map_zero,add_zero] at he
  rw [hom,sd,realize_d,he,map_sub,Affine.whole,realize_e,act_identity,
      LinearMap.sub_apply,LinearMap.id_apply]

end
end WildKnot.Singular.PathModel.Pullback
