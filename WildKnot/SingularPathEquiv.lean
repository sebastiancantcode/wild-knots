module

public import WildKnot.SingularTwisted

@[expose] public section

/-!
# Comparing twisted singular chains with PathBar

The identification is on generators in degrees zero, one and two.
Boundary commutation includes both the transported initial sheet and the
character multiplier on the face opposite the first vertex.
-/

namespace WildKnot.Singular.PathModel
noncomputable section
open PathBar

variable {X : Type} [TopologicalSpace X] {x₀ : X} {r n : ℕ}
  (R : Routes x₀) (D : Fox.System (Loops x₀) r)

def verts : T X r 0 ≃ₗ[Coeff] V X r :=
  Finsupp.domLCongr ((Equiv.refl (Fin r)).prodCongr point)

def arrows : T X r 1 ≃ₗ[Coeff] E X r :=
  Finsupp.domLCongr ((Equiv.refl (Fin r)).prodCongr edge)

def triangles : T X r 2 ≃ₗ[Coeff] PathBar.Singular.Simplices X r :=
  Finsupp.domLCongr ((Equiv.refl (Fin r)).prodCongr simplex)

theorem verts_basis (j : Fin r) (φ : S X 1) :
    verts (basis j φ) = PathBar.point j (point φ) := by
  rw [verts,basis,Finsupp.domLCongr_single]
  rfl

theorem arrows_basis (j : Fin r) (φ : S X 2) :
    arrows (basis j φ) = PathBar.edge j (edge φ).p := by
  rw [arrows,basis,Finsupp.domLCongr_single]
  rfl

theorem triangles_basis (j : Fin r) (φ : S X 3) :
    triangles (basis j φ) = Finsupp.single (j,simplex φ) 1 := by
  rw [triangles,basis,Finsupp.domLCongr_single]
  rfl

theorem edge_congr {x y u v : X} (j : Fin r) {p : Path x y} {q : Path u v}
    (h : ∀ t, p t = q t) : PathBar.edge j p = PathBar.edge j q := by
  have hx := p.source.symm.trans ((h 0).trans q.source)
  have hy := p.target.symm.trans ((h 1).trans q.target)
  subst u v
  rw [show p = q by ext;exact h _]

theorem act_face (j : Fin r) (φ : S X (n+2)) (i : Fin (n+2)) :
    act R D (Param.faceIn i) (basis j φ) = D.χ (route R φ (faceMap i (vertex n))) •
      basis (D.act j (route R φ (faceMap i (vertex n)))) (face φ i) :=
  act_basis R D _ _ _

theorem act_face_succ (j : Fin r) (φ : S X (n+2)) (i : Fin (n+1)) :
    act R D (Param.faceIn i.succ) (basis j φ) = basis j (face φ i.succ) := by
  rw [act_face,first_fixed,route_vertex,map_one,D.act_id,one_smul]

theorem d₁_comm (x : T X r 1) : verts (d R D 0 x) = d₁ R D (arrows x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single z a =>
    rcases z with ⟨j,φ⟩
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change verts (d R D 0 (basis j φ)) = d₁ R D (arrows (basis j φ))
    rw [d_apply,Fin.sum_univ_two,arrows_basis,d₁_edge,act_face,route_edge,
      show (1 : Fin 2) = (0 : Fin 1).succ from rfl,act_face_succ]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,zero_add,pow_one,
      neg_smul,map_add,map_smul,map_neg,verts_basis,target]
    rw [show (0 : Fin 1).succ = 1 from rfl,source,sub_eq_add_neg]

theorem d₂_comm (x : T X r 2) :
    arrows (d R D 1 x) = PathBar.Singular.boundary R D (triangles x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | single z a =>
    rcases z with ⟨j,φ⟩
    rw [← Finsupp.smul_single_one,map_smul,map_smul,map_smul,map_smul]
    apply congrArg (a • ·)
    change arrows (d R D 1 (basis j φ)) = PathBar.Singular.boundary R D (triangles (basis j φ))
    rw [d_apply,Fin.sum_univ_succ,Fin.sum_univ_two,triangles_basis,
      PathBar.Singular.boundary_formula,act_face,route_triangle,act_face_succ,act_face_succ]
    norm_num [arrows_basis,show (0 : Fin 2).succ = 1 from rfl,
      show (1 : Fin 2).succ = 2 from rfl]
    rw [edge_congr _ (side₀ φ),edge_congr _ (side₁ φ),edge_congr _ (side₂ φ)]
    abel

theorem d_square (x : T X r 2) : d R D 0 (d R D 1 x) = 0 := by
  apply verts.injective
  rw [map_zero,d₁_comm,d₂_comm]
  exact (PathBar.Singular.complex R D).sq _

abbrev complex : MV.Chain where
  C₀ := T X r 0
  C₁ := T X r 1
  C₂ := T X r 2
  d₁ := d R D 0
  d₂ := d R D 1
  sq := d_square R D

def toPath : MV.Map (complex R D) (PathBar.Singular.complex R D) where
  f₀ := verts.toLinearMap
  f₁ := arrows.toLinearMap
  f₂ := triangles.toLinearMap
  comm₁ x := (d₁_comm R D x).symm
  comm₂ x := (d₂_comm R D x).symm

end
end WildKnot.Singular.PathModel

namespace WildKnot
noncomputable section

theorem MV.Map.induced_bijective_of_components {A B : MV.Chain} (f : MV.Map A B)
    (h₀ : Function.Injective f.f₀) (h₁ : Function.Bijective f.f₁)
    (h₂ : Function.Surjective f.f₂) : Function.Bijective f.induced := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := A.represent z
    rw [f.induced_cls,B.cls_zero] at hz
    obtain ⟨y,hy⟩ := hz
    obtain ⟨u,rfl⟩ := h₂ y
    exact (A.cls_zero hx).mpr ⟨u,h₁.1 ((f.comm₂ u).symm.trans hy)⟩
  · intro z
    obtain ⟨x,hx,rfl⟩ := B.represent z
    obtain ⟨u,rfl⟩ := h₁.2 x
    have hu : A.d₁ u = 0 := h₀ (by rw [← f.comm₁,hx,map_zero])
    exact ⟨A.cls u hu,f.induced_cls hu⟩

namespace Singular.PathModel
open PathBar
variable {X : Type} [TopologicalSpace X] {x₀ : X} {r : ℕ}
    (R : Routes x₀) (D : Fox.System (Loops x₀) r)

def pathEquiv : (complex R D).H₁ ≃ₗ[Coeff] (PathBar.Singular.complex R D).H₁ :=
  LinearEquiv.ofBijective _ ((toPath R D).induced_bijective_of_components
    verts.injective arrows.bijective triangles.surjective)

end Singular.PathModel
end
end WildKnot
