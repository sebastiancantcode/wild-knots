module

public import WildKnot.CutComparisonPath

@[expose] public section

/-!
# Comparing the simplex and path descriptions of the pullback complex
-/

namespace WildKnot.Singular.PathModel.Pullback
noncomputable section
open PathBar

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {k m n : ℕ}
  (π : C(Y,X)) (R : Routes x₀) (χ : Loops x₀ →* Coeff)

def verts : T Y 0 ≃ₗ[Coeff] (Y →₀ Coeff) := Finsupp.domLCongr point

def arrows : T Y 1 ≃ₗ[Coeff] (Arrow Y →₀ Coeff) := Finsupp.domLCongr edge

def triangles : T Y 2 ≃ₗ[Coeff] (C(PathBar.Δ,Y) →₀ Coeff) := Finsupp.domLCongr simplex

theorem verts_basis (φ : S Y 1) : verts (basis φ) = Total.vertex (point φ) := by
  rw [verts,basis,Finsupp.domLCongr_single]
  rfl

theorem arrows_basis (φ : S Y 2) : arrows (basis φ) = Total.arrow (edge φ).p := by
  rw [arrows,basis,Finsupp.domLCongr_single]
  rfl

theorem triangles_basis (φ : S Y 3) :
    triangles (basis φ) = Total.simplex (simplex φ) := by
  rw [triangles,basis,Finsupp.domLCongr_single]
  rfl

theorem act_face (φ : S Y (n+2)) (i : Fin (n+2)) :
    act π R χ (Param.faceIn i) (basis φ) = χ (route R (π.comp φ) (faceMap i (vertex n))) •
      basis (face φ i) :=
  act_basis π R χ _ _

theorem act_face_succ (φ : S Y (n+2)) (i : Fin (n+1)) :
    act π R χ (Param.faceIn i.succ) (basis φ) = basis (face φ i.succ) := by
  rw [act_face,first_fixed,route_vertex,map_one,one_smul]

theorem d₁_comm (x : T Y 1) : verts (d π R χ 0 x) = Total.vertexBd π R χ (arrows x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single φ a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change verts (d π R χ 0 (basis φ)) = Total.vertexBd π R χ (arrows (basis φ))
    rw [d_apply,Fin.sum_univ_two,arrows_basis,Total.vertexBd_arrow,act_face,route_edge,
      show χ (R.close (edge (π.comp φ)).p) = Total.transport π R χ (edge φ).p from rfl,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl,act_face_succ]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,zero_add,pow_one,
      neg_smul,map_add,map_smul,map_neg,verts_basis,target]
    rw [show (0 : Fin 1).succ = 1 from rfl,source,sub_eq_add_neg]

theorem d₂_comm (x : T Y 2) :
    arrows (d π R χ 1 x) = Total.faceBd π R χ (triangles x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single φ a =>
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change arrows (d π R χ 1 (basis φ)) = Total.faceBd π R χ (triangles (basis φ))
    rw [d_apply,Fin.sum_univ_succ,Fin.sum_univ_two,triangles_basis,
      Total.faceBd_simplex,act_face,route_triangle,
      show χ (R.close (Triangle.p (simplex (π.comp φ)))) =
        Total.transport π R χ (Triangle.p (simplex φ)) from rfl,act_face_succ,act_face_succ]
    norm_num [arrows_basis,show (0 : Fin 2).succ = 1 from rfl,
      show (1 : Fin 2).succ = 2 from rfl]
    rw [(Total.path_eq π R χ (side₀ φ)).1,(Total.path_eq π R χ (side₁ φ)).1,
      (Total.path_eq π R χ (side₂ φ)).1]
    abel

theorem d_square (x : T Y 2) : d π R χ 0 (d π R χ 1 x) = 0 := by
  apply verts.injective
  rw [map_zero,d₁_comm,d₂_comm]
  exact (Total.complex π R χ).sq _

abbrev complex : MV.Chain where
  C₀ := T Y 0
  C₁ := T Y 1
  C₂ := T Y 2
  d₁ := d π R χ 0
  d₂ := d π R χ 1
  sq := d_square π R χ

def toPath : MV.Map (complex π R χ) (Total.complex π R χ) where
  f₀ := verts.toLinearMap
  f₁ := arrows.toLinearMap
  f₂ := triangles.toLinearMap
  comm₁ x := (d₁_comm π R χ x).symm
  comm₂ x := (d₂_comm π R χ x).symm

def pathEquiv : (complex π R χ).H₁ ≃ₗ[Coeff] (Total.complex π R χ).H₁ :=
  LinearEquiv.ofBijective _ ((toPath π R χ).induced_bijective_of_components
    verts.injective arrows.bijective triangles.surjective)

end
end WildKnot.Singular.PathModel.Pullback
