module

public import WildKnot.PathBarTriangle
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section

/-!
# Comparing a covering space with labelled simplices on its base

A numbering of one fiber determines, by transport, a numbering of all
fibers. An upstairs simplex is uniquely specified by a simplex downstairs
and the sheet over its initial vertex. The comparison is a linear
equivalence in each degree, compatible with the twisted differentials.
-/

namespace WildKnot.PathBar
open Path.Homotopic.Quotient Topology Set
noncomputable section

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X] {b : X} {r : ℕ}

theorem convex_region : Convex ℝ region := by
  intro p hp q hq a c ha hc he
  obtain ⟨hp₀,hp₁,hp₂⟩ := hp
  obtain ⟨hq₀,hq₁,hq₂⟩ := hq
  change 0 ≤ a * p.2 + c * q.2 ∧
    a * p.2 + c * q.2 ≤ a * p.1 + c * q.1 ∧ a * p.1 + c * q.1 ≤ 1
  exact ⟨add_nonneg (mul_nonneg ha hp₀) (mul_nonneg hc hq₀),
    add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hq₁ hc),
    (add_le_add (mul_le_of_le_one_right ha hp₂) (mul_le_of_le_one_right hc hq₂)).trans he.le⟩

/-- Paths with their endpoints recover exactly the continuous maps on the interval. -/
def arrowEquiv : Arrow X ≃ C(unitInterval,X) where
  toFun a := a.p.toContinuousMap
  invFun f := ⟨f 0, f 1, ⟨f,rfl,rfl⟩⟩
  right_inv _ := rfl
  left_inv a := by
    obtain ⟨x,y,⟨f,h₀,h₁⟩⟩ := a
    subst x y
    rfl

/-- Matching the monodromy with a sheet action is a condition at the basepoint. -/
structure Numbering (p : C(Y,X)) (D : Fox.System (Loops b) r) where
  cov : IsCoveringMap p
  index : Fin r ≃ (p ⁻¹' {b})
  action : ∀ j (g : Loops b),
    cov.monodromy g.unop.toPath (index j) = index (D.act j g)

namespace Numbering
variable {p : C(Y,X)} {D : Fox.System (Loops b) r} (N : Numbering p D) (R : Routes b)

def fiber (x : X) : (p ⁻¹' {x}) ≃ Fin r :=
  (Equiv.ofBijective (N.cov.monodromy (Path.Homotopic.Quotient.mk (R.go x)).symm)
    (N.cov.monodromy_bijective _)).trans N.index.symm

def label (y : Y) : Fin r := N.fiber R (p y) ⟨y,rfl⟩

theorem label_comp {x : X} (a : p ⁻¹' {x}) : N.label R a.val = N.fiber R x a := by
  rcases a with ⟨y,h⟩
  change p y = x at h
  subst x
  rfl

theorem unique {y z : Y} (he : p y = p z) (hi : N.label R y = N.label R z) :
    y = z := by
  let a : p ⁻¹' {p z} := ⟨y,he⟩
  let c : p ⁻¹' {p z} := ⟨z,rfl⟩
  have h : N.label R a.val = N.label R c.val := hi
  rw [N.label_comp,N.label_comp] at h
  exact congrArg Subtype.val ((N.fiber R _).injective h)

theorem exists_label (x : X) (j : Fin r) : ∃ y, N.label R y = j ∧ p y = x := by
  obtain ⟨a,h⟩ := (N.fiber R x).surjective j
  exact ⟨a.val,(N.label_comp R a).trans h,a.property⟩

theorem index_label (y : Y) :
    N.index (N.label R y) =
      N.cov.monodromy (Path.Homotopic.Quotient.mk (R.go (p y))).symm ⟨y,rfl⟩ := by
  exact N.index.apply_symm_apply _

/-- The sheet at the other end of an upstairs edge is the prescribed
transport of its initial sheet along the projected path. -/
theorem endpoint {y z : Y} (q : Path y z) :
    D.act (N.label R y) (R.close (q.map p.continuous)) = N.label R z := by
  apply N.index.injective
  rw [← N.action, N.index_label, N.index_label]
  change N.cov.monodromy
    (((Path.Homotopic.Quotient.mk (R.go (p y))).trans
      (Path.Homotopic.Quotient.mk (q.map p.continuous))).trans
      (Path.Homotopic.Quotient.mk (R.go (p z))).symm) _ = _
  rw [IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply,
    ← N.cov.monodromy_trans_apply (Path.Homotopic.Quotient.mk (R.go (p y))).symm, symm_trans, IsCoveringMap.monodromy_refl,
    id_eq, mk_map q p]
  exact congrArg (N.cov.monodromy _) (N.cov.monodromy_map (Path.Homotopic.Quotient.mk q))

def vertices : Y ≃ Fin r × X :=
  Equiv.ofBijective (fun y => (N.label R y,p y)) (by
    constructor
    · exact fun _ _ h => N.unique R (congrArg Prod.snd h) (congrArg Prod.fst h)
    · rintro ⟨j,x⟩
      obtain ⟨y,h₁,h₂⟩ := N.exists_label R x j
      exact ⟨y,Prod.ext h₁ h₂⟩)

def simplices {A : Type} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocallyPathConnectedSpace A] (x : A) : C(A,Y) ≃ Fin r × C(A,X) :=
  Equiv.ofBijective (fun f => (N.label R (f x),p.comp f)) (by
    constructor
    · intro f g h
      have he : p ∘ f = p ∘ g := congrArg (fun z : Fin r × C(A,X) => ⇑z.2) h
      have hi : f x = g x :=
        N.unique R (congrFun he x) (congrArg Prod.fst h)
      exact DFunLike.coe_injective (N.cov.eq_of_comp_eq f.continuous g.continuous he x hi)
    · rintro ⟨j,g⟩
      obtain ⟨y,h₁,h₂⟩ := N.exists_label R (g x) j
      obtain ⟨f,⟨hf,he⟩,_⟩ := N.cov.existsUnique_continuousMap_lifts g x y h₂
      exact ⟨f,Prod.ext ((congrArg (N.label R) hf).trans h₁) (DFunLike.coe_injective he)⟩)

def arrows : Arrow Y ≃ Fin r × Arrow X := by
  let : ContractibleSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  let : LocallyPathConnectedSpace unitInterval :=
    (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).locallyPathConnectedSpace _
  exact arrowEquiv.trans ((N.simplices R (0 : unitInterval)).trans
    ((Equiv.refl _).prodCongr arrowEquiv.symm))

theorem arrows_apply {y z : Y} (q : Path y z) :
    N.arrows R ⟨y,z,q⟩ = (N.label R y,⟨p y,p z,q.map p.continuous⟩) := by
  obtain ⟨f,h₀,h₁⟩ := q
  subst y z
  rfl

def triangles : C(Δ,Y) ≃ Fin r × C(Δ,X) := by
  let : ContractibleSpace Δ := convex_region.contractibleSpace ⟨_,(Triangle.e₀₁ 0).property⟩
  let : LocallyPathConnectedSpace Δ := convex_region.locallyPathConnectedSpace _
  exact N.simplices R (Triangle.e₀₁ 0)

theorem triangles_apply (f : C(Δ,Y)) :
    N.triangles R f = (N.label R (f (Triangle.e₀₁ 0)), p.comp f) := rfl

end Numbering

namespace Total

variable (p : C(Y,X)) (R : Routes b) (χ : Loops b →* Coeff)

def vertex (y : Y) : Y →₀ Coeff := Finsupp.single y 1

def arrow {y z : Y} (q : Path y z) : Arrow Y →₀ Coeff := Finsupp.single ⟨y,z,q⟩ 1

def transport {y z : Y} (q : Path y z) : Coeff := χ (R.close (q.map p.continuous))

def vertexBd : (Arrow Y →₀ Coeff) →ₗ[Coeff] (Y →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun e =>
    transport p R χ e.p • vertex e.finish - vertex e.start

theorem vertexBd_arrow {y z : Y} (q : Path y z) :
    vertexBd p R χ (arrow q) = transport p R χ q • vertex z - vertex y := by
  simp [vertexBd,arrow]

/-- Twisted singular boundary on genuine singular two-simplices in Y, using
the pullback of the coefficient system under p. -/
def faceBd : (C(Δ,Y) →₀ Coeff) →ₗ[Coeff] (Arrow Y →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun f =>
    transport p R χ (Triangle.p f) • arrow (Triangle.q f)
      - arrow (Triangle.u f) + arrow (Triangle.p f)

theorem flat (f : C(Δ,Y)) : transport p R χ (Triangle.u f) =
    transport p R χ (Triangle.p f) * transport p R χ (Triangle.q f) := by
  change χ (R.close (Triangle.u (p.comp f))) =
      χ (R.close (Triangle.p (p.comp f))) * χ (R.close (Triangle.q (p.comp f)))
  exact (congrArg χ (close_face R (Triangle.face (p.comp f)))).trans (map_mul χ _ _)

theorem sq (c : C(Δ,Y) →₀ Coeff) : vertexBd p R χ (faceBd p R χ c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single f a =>
    simp only [faceBd,Finsupp.linearCombination_single,map_smul,map_sub,map_add,
      vertexBd_arrow,flat,mul_smul,smul_add,smul_sub]
    abel

/-- Ordinary, unlabelled, twisted singular chains of the total space. -/
abbrev complex : MV.Chain where
  C₀ := Y →₀ Coeff
  C₁ := Arrow Y →₀ Coeff
  C₂ := C(Δ,Y) →₀ Coeff
  d₁ := vertexBd p R χ
  d₂ := faceBd p R χ
  sq := sq p R χ

end Total

namespace Numbering

variable {p : C(Y,X)} {D : Fox.System (Loops b) r} (N : Numbering p D) (R : Routes b)

def vMap : (Y →₀ Coeff) ≃ₗ[Coeff] V X r := Finsupp.domLCongr (N.vertices R)

def eMap : (Arrow Y →₀ Coeff) ≃ₗ[Coeff] E X r := Finsupp.domLCongr (N.arrows R)

def tMap : (C(Δ,Y) →₀ Coeff) ≃ₗ[Coeff] Singular.Simplices X r :=
  Finsupp.domLCongr (N.triangles R)

@[simp] theorem vMap_vertex (y : Y) :
    N.vMap R (Total.vertex y) = point (N.label R y) (p y) := by
  rw [vMap, Total.vertex,Finsupp.domLCongr_single]
  rfl

@[simp] theorem eMap_arrow {y z : Y} (q : Path y z) :
    N.eMap R (Total.arrow q) = edge (N.label R y) (q.map p.continuous) := by
  rw [eMap,Total.arrow,Finsupp.domLCongr_single,arrows_apply]
  rfl

@[simp] theorem tMap_triangle (f : C(Δ,Y)) :
    N.tMap R (Finsupp.single f 1) =
      Finsupp.single (N.label R (f (Triangle.e₀₁ 0)), p.comp f) 1 := by
  rw [tMap, Finsupp.domLCongr_single, triangles_apply]

theorem comm₁ (c : Arrow Y →₀ Coeff) :
    d₁ R D (N.eMap R c) = N.vMap R (Total.vertexBd p R D.χ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single e a =>
    obtain ⟨y,z,q⟩ := e
    rw [← Finsupp.smul_single_one]
    change d₁ R D (N.eMap R (a • Total.arrow q)) =
      N.vMap R (Total.vertexBd p R D.χ (a • Total.arrow q))
    simp [Total.vertexBd_arrow,N.endpoint,Total.transport]

theorem comm₂ (c : C(Δ,Y) →₀ Coeff) :
    Singular.boundary R D (N.tMap R c) = N.eMap R (Total.faceBd p R D.χ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single f a =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul,tMap_triangle,Singular.boundary_formula, Total.faceBd,
      Finsupp.linearCombination_single,one_smul,map_sub,map_add,eMap_arrow]
    have h := N.endpoint R (Triangle.p f)
    change D.act (N.label R (f (Triangle.e₀₁ 0))) (R.close (Triangle.p (p.comp f))) = _ at h
    rw [h]
    rfl

def forward : MV.Map (Total.complex p R D.χ) (Singular.complex R D) where
  f₀ := (N.vMap R).toLinearMap
  f₁ := (N.eMap R).toLinearMap
  f₂ := (N.tMap R).toLinearMap
  comm₁ := N.comm₁ R
  comm₂ := N.comm₂ R

def backward : MV.Map (Singular.complex R D) (Total.complex p R D.χ) where
  f₀ := (N.vMap R).symm.toLinearMap
  f₁ := (N.eMap R).symm.toLinearMap
  f₂ := (N.tMap R).symm.toLinearMap
  comm₁ c := by
    apply (N.vMap R).injective
    change N.vMap R (Total.vertexBd p R D.χ ((N.eMap R).symm c)) =
      N.vMap R ((N.vMap R).symm (d₁ R D c))
    rw [← N.comm₁,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  comm₂ c := by
    apply (N.eMap R).injective
    change N.eMap R (Total.faceBd p R D.χ ((N.tMap R).symm c)) =
      N.eMap R ((N.eMap R).symm (Singular.boundary R D c))
    rw [← N.comm₂,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]

theorem left : Function.LeftInverse (N.backward R).induced (N.forward R).induced := by
  intro c
  obtain ⟨x,hx,rfl⟩ := (Total.complex p R D.χ).represent c
  rw [MV.Map.induced_cls,MV.Map.induced_cls]
  apply ((Total.complex p R D.χ).cls_eq _ _).mpr
  refine ⟨0,?_⟩
  change Total.faceBd p R D.χ 0 = (N.eMap R).symm (N.eMap R x) - x
  rw [map_zero,LinearEquiv.symm_apply_apply,sub_self]

theorem right : Function.RightInverse (N.backward R).induced (N.forward R).induced := by
  intro c
  obtain ⟨x,hx,rfl⟩ := (Singular.complex R D).represent c
  rw [MV.Map.induced_cls,MV.Map.induced_cls]
  apply ((Singular.complex R D).cls_eq _ _).mpr
  refine ⟨0,?_⟩
  change Singular.boundary R D 0 = N.eMap R ((N.eMap R).symm x) - x
  rw [map_zero,LinearEquiv.apply_symm_apply,sub_self]

def equiv :
    (Total.complex p R D.χ).H₁ ≃ₗ[Coeff] (Singular.complex R D).H₁ :=
  LinearEquiv.ofBijective (N.forward R).induced ⟨(N.left R).injective,(N.right R).surjective⟩

/-- The twisted homology of the covering space is identified with the
lifted nine-generator complex given a matching basepoint presentation. -/
def matrixEquiv {perm : Equiv.Perm (Fin r)} {t₀ s₀ : Coeff}
    (P : Fox.Presents D perm t₀ s₀) :
    (Total.complex p R D.χ).H₁ ≃ₗ[Coeff] Cover.H₁ perm t₀ s₀ :=
  (N.equiv R).trans (Singular.matrixEquiv R D P)

end Numbering

end
end WildKnot.PathBar
