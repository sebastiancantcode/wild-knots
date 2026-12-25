module

public import WildKnot.SingularTransport

@[expose] public section

/-!
# Twisted barycentric subdivision

Affine reparametrizations act on singular chains with the prescribed
initial-sheet transport. This is a contravariant action. As a result the
universal affine subdivision and homotopy give the same identities with
local coefficients as they do on ordinary chains.
-/

namespace WildKnot.Singular.PathModel
noncomputable section
open PathBar

variable {X : Type} [TopologicalSpace X] {x₀ : X} {r k m n : ℕ}
  (R : Routes x₀) (D : Fox.System (Loops x₀) r)

/-- Twisted chains with n+1 vertices, in geometric degree n. -/
abbrev T (X : Type) [TopologicalSpace X] (r n : ℕ) := (Fin r × S X (n+1)) →₀ Coeff

def basis (j : Fin r) (φ : S X (n+1)) : T X r n := Finsupp.single (j,φ) 1

def affine (p : Param m n) : C(Δ n,Δ m) where
  toFun u := ⟨p.val u.val,(p.mass _).trans u.property⟩
  continuous_toFun := Continuous.subtype_mk (p.cont.comp continuous_subtypeVal) _

def act (p : Param (m+1) (n+1)) : T X r m →ₗ[Coeff] T X r n :=
  Finsupp.linearCombination Coeff fun z =>
    let g := route R z.2 (affine p (vertex n))
    D.χ g • basis (D.act z.1 g) (z.2.comp (affine p))

theorem act_basis (p : Param (m+1) (n+1)) (j : Fin r) (φ : S X (m+1)) :
    act R D p (basis j φ) = D.χ (route R φ (affine p (vertex n))) •
      basis (D.act j (route R φ (affine p (vertex n)))) (φ.comp (affine p)) := by
  simp [act,basis]

theorem act_comp (p : Param (k+1) (m+1)) (q : Param (m+1) (n+1)) :
    act R D (p.comp q) = (act R D q).comp (act R D p) := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single z a =>
    rcases z with ⟨j,φ⟩
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    apply congrArg (a • ·)
    change act R D _ (basis j φ) = act R D q (act R D p (basis j φ))
    rw [act_basis,act_basis,map_smul,act_basis,show affine (p.comp q) (vertex n) =
      affine p (affine q (vertex n)) from rfl,route_comp,map_mul,D.act_mul,mul_smul]
    rfl

theorem act_identity (n : ℕ) : act R D (Param.identity (n+1)) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single z a =>
    rcases z with ⟨j,φ⟩
    rw [← Finsupp.smul_single_one,map_smul,map_smul]
    apply congrArg (a • ·)
    change act R D _ (basis j φ) = basis j φ
    rw [act_basis,show affine (Param.identity (n+1)) (vertex n) = vertex n from rfl,
      route_vertex,map_one,D.act_id,one_smul]
    rfl

def realize : Affine.C (m+1) (n+1) →ₗ[ℚ] (T X r m →ₗ[Coeff] T X r n) :=
  Finsupp.linearCombination ℚ (act R D)

theorem realize_e (p : Param (m+1) (n+1)) :
    realize R D (Affine.e p) = act R D p := by simp [realize,Affine.e]

def d (n : ℕ) : T X r (n+1) →ₗ[Coeff] T X r n :=
  ∑ i : Fin (n+2), (-1 : ℚ)^i.val • act R D (Param.faceIn i)

theorem d_apply (x : T X r (n+1)) :
    d R D n x = ∑ i : Fin (n+2), (-1 : ℚ)^i.val • act R D (Param.faceIn i) x := by
  simp [d,LinearMap.sum_apply]

theorem realize_d (p : Affine.C (m+1) (n+2)) (x : T X r m) :
    d R D n (realize R D p x) = realize R D (Affine.d (n+1) p) x := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | single p a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply,LinearMap.map_smul_of_tower]
    apply congrArg (a • ·)
    change d R D n (realize R D (Affine.e p) x) = realize R D (Affine.d _ (Affine.e p)) x
    rw [realize_e,d_apply,Affine.d_e,map_sum]
    simp only [LinearMap.sum_apply,map_smul,LinearMap.smul_apply,realize_e,Param.face,act_comp,
      LinearMap.comp_apply]

theorem realize_push (i : Fin (m+2)) (p : Affine.C (m+1) (n+1)) (x : T X r (m+1)) :
    realize R D (Affine.push (Param.faceIn i) _ p) x =
      realize R D p (act R D (Param.faceIn i) x) := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,hp,hq]
  | single p a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,LinearMap.smul_apply,
      LinearMap.smul_apply]
    apply congrArg (a • ·)
    change realize R D (Affine.push _ _ (Affine.e p)) x =
      realize R D (Affine.e p) (act R D _ x)
    rw [Affine.push_e,realize_e,realize_e,act_comp,LinearMap.comp_apply]

theorem realize_alt (p : Affine.C (m+1) (n+1)) (x : T X r (m+1)) :
    realize R D (Affine.alt (m+1) p) x = realize R D p (d R D m x) := by
  rw [Affine.alt_apply,d_apply]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,realize_push,
    LinearMap.map_smul_of_tower]

def sd (n : ℕ) : T X r n →ₗ[Coeff] T X r n := realize R D (Affine.sd (n+1))
def hom (n : ℕ) : T X r n →ₗ[Coeff] T X r (n+1) := realize R D (Affine.hom (n+1))

theorem d_sd (x : T X r (n+1)) : d R D n (sd R D (n+1) x) = sd R D n (d R D n x) := by
  rw [sd,sd,realize_d,Affine.d_sd,realize_alt]

theorem d_hom (x : T X r (n+1)) :
    d R D (n+1) (hom R D (n+1) x) + hom R D n (d R D n x) = x - sd R D (n+1) x := by
  rw [hom,hom,sd,realize_d,← realize_alt,← LinearMap.add_apply,← map_add,Affine.d_hom,
    map_sub,Affine.whole,realize_e,act_identity,LinearMap.sub_apply,LinearMap.id_apply]

theorem d_hom_zero (x : T X r 0) :
    d R D 0 (hom R D 0 x) = x - sd R D 0 x := by
  have he := Affine.d_hom 0
  rw [show Affine.hom 0 = 0 from rfl,map_zero,add_zero] at he
  rw [hom,sd,realize_d,he,map_sub,Affine.whole,realize_e,act_identity,
      LinearMap.sub_apply,LinearMap.id_apply]

end
end WildKnot.Singular.PathModel
