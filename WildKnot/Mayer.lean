module

public import WildKnot.Gluing

@[expose] public section

/-!
# Mayer–Vietoris in degree one

A direct diagram chase for short exact sequences of Laurent-linear complexes,
without any finite-dimensionality assumption. Only degrees 0 through 2 are
needed for exactness at the middle group and surjectivity at the right.
-/

namespace WildKnot.MV
noncomputable section

/-- The three terms needed to define first homology. -/
structure Chain where
  C₂ : Type
  C₁ : Type
  C₀ : Type
  [add₂ : AddCommGroup C₂]
  [add₁ : AddCommGroup C₁]
  [add₀ : AddCommGroup C₀]
  [mod₂ : Module Coeff C₂]
  [mod₁ : Module Coeff C₁]
  [mod₀ : Module Coeff C₀]
  d₂ : C₂ →ₗ[Coeff] C₁
  d₁ : C₁ →ₗ[Coeff] C₀
  sq : ∀ x, d₁ (d₂ x) = 0

attribute [instance] Chain.add₂ Chain.add₁ Chain.add₀ Chain.mod₂ Chain.mod₁ Chain.mod₀

namespace Chain

variable (A : Chain)

abbrev cycles := LinearMap.ker A.d₁

abbrev boundaries := (LinearMap.range A.d₂).comap A.cycles.subtype

abbrev H₁ := ↥A.cycles ⧸ A.boundaries

abbrev cls (x : A.C₁) (hx : A.d₁ x = 0) : A.H₁ :=
  Submodule.Quotient.mk (⟨x,hx⟩ : A.cycles)

theorem represent (z : A.H₁) : ∃ (x : A.C₁) (hx : A.d₁ x = 0), A.cls x hx = z := by
  obtain ⟨⟨x,hx⟩,rfl⟩ := Submodule.Quotient.mk_surjective A.boundaries z
  exact ⟨x,hx,rfl⟩

theorem cls_zero {x : A.C₁} (hx : A.d₁ x = 0) :
    A.cls x hx = 0 ↔ ∃ y, A.d₂ y = x :=
  Submodule.Quotient.mk_eq_zero A.boundaries

theorem cls_eq {x y : A.C₁} (hx : A.d₁ x = 0) (hy : A.d₁ y = 0) :
    A.cls x hx = A.cls y hy ↔ ∃ z, A.d₂ z = x - y :=
  Submodule.Quotient.eq A.boundaries

theorem vanishing : Subsingleton A.H₁ ↔ Function.Exact A.d₂ A.d₁ := by
  constructor
  · intro hs x
    constructor
    · exact fun hx => (A.cls_zero hx).mp (hs.elim _ _)
    · rintro ⟨y,rfl⟩
      exact A.sq y
  · intro he
    have h : ∀ z : A.H₁, z = 0 := by
      intro z
      obtain ⟨x,hx,rfl⟩ := A.represent z
      exact (A.cls_zero hx).mpr ((he x).mp hx)
    exact ⟨fun u v => (h u).trans (h v).symm⟩

end Chain

/-- A chain map in the three relevant degrees. -/
structure Map (A B : Chain) where
  f₂ : A.C₂ →ₗ[Coeff] B.C₂
  f₁ : A.C₁ →ₗ[Coeff] B.C₁
  f₀ : A.C₀ →ₗ[Coeff] B.C₀
  comm₂ : ∀ x, B.d₂ (f₂ x) = f₁ (A.d₂ x)
  comm₁ : ∀ x, B.d₁ (f₁ x) = f₀ (A.d₁ x)

namespace Map

variable {A B : Chain} (F : Map A B)

theorem cycle {x : A.C₁} (hx : A.d₁ x = 0) : B.d₁ (F.f₁ x) = 0 := by
  rw [F.comm₁,hx,map_zero]

def onCycles : A.cycles →ₗ[Coeff] B.cycles :=
  F.f₁.restrict (fun _ hx => F.cycle hx)

theorem preserves : A.boundaries ≤ B.boundaries.comap F.onCycles := by
  intro x hx
  obtain ⟨y,hy⟩ := (show ∃ y, A.d₂ y = x.val from hx)
  exact ⟨F.f₂ y, (F.comm₂ y).trans (congrArg F.f₁ hy)⟩

def induced : A.H₁ →ₗ[Coeff] B.H₁ :=
  A.boundaries.mapQ B.boundaries F.onCycles F.preserves

@[simp] theorem induced_cls {x : A.C₁} (hx : A.d₁ x = 0) :
    F.induced (A.cls x hx) = B.cls (F.f₁ x) (F.cycle hx) :=
  Submodule.mapQ_apply A.boundaries B.boundaries F.onCycles ⟨x,hx⟩

end Map

/-- Degreewise short exactness. -/
structure Short {A B C : Chain} (F : Map A B) (G : Map B C) : Prop where
  inj₀ : Function.Injective F.f₀
  inj₁ : Function.Injective F.f₁
  inj₂ : Function.Injective F.f₂
  exact₀ : Function.Exact F.f₀ G.f₀
  exact₁ : Function.Exact F.f₁ G.f₁
  exact₂ : Function.Exact F.f₂ G.f₂
  surj₀ : Function.Surjective G.f₀
  surj₁ : Function.Surjective G.f₁
  surj₂ : Function.Surjective G.f₂

namespace Short

variable {A B C : Chain} {F : Map A B} {G : Map B C} (h : Short F G)
include h

/-- A cycle mapping to a boundary can be corrected by a lifted boundary.
The corrected cycle lies in the image of the intersection. -/
theorem exactness : Function.Exact F.induced G.induced := by
  intro z
  obtain ⟨x,hx,rfl⟩ := B.represent z
  constructor
  · intro he
    rw [G.induced_cls, C.cls_zero] at he
    obtain ⟨v,hv⟩ := he
    obtain ⟨y,rfl⟩ := h.surj₂ v
    rw [G.comm₂] at hv
    have hc : G.f₁ (x-B.d₂ y) = 0 := by rw [map_sub,hv,sub_self]
    obtain ⟨a,ha⟩ := (h.exact₁ _).mp hc
    have hz : A.d₁ a = 0 := by
      apply h.inj₀
      rw [← F.comm₁,ha,map_sub,hx,B.sq,sub_zero,map_zero]
    refine ⟨A.cls a hz, Eq.symm ?_⟩
    rw [F.induced_cls, B.cls_eq, ha]
    exact ⟨y, (sub_sub_cancel x _).symm⟩
  · rintro ⟨u,hu⟩
    rw [← hu]
    obtain ⟨a,ha,rfl⟩ := A.represent u
    rw [F.induced_cls, G.induced_cls, C.cls_zero]
    exact ⟨0, by rw [h.exact₁.apply_apply_eq_zero,map_zero]⟩

/-- Vanishing H₀ of the intersection lets us lift any cycle to a cycle. -/
theorem lift_cycle (h₀ : Function.Surjective A.d₁) (z : C.C₁) (hz : C.d₁ z = 0) :
    ∃ x, B.d₁ x = 0 ∧ G.f₁ x = z := by
  obtain ⟨x,rfl⟩ := h.surj₁ z
  rw [G.comm₁] at hz
  obtain ⟨a,ha⟩ := (h.exact₀ _).mp hz
  obtain ⟨b,rfl⟩ := h₀ a
  refine ⟨x-F.f₁ b,?_,?_⟩
  · rw [map_sub,F.comm₁,ha,sub_self]
  · rw [map_sub,h.exact₁.apply_apply_eq_zero,sub_zero]

theorem surjective (h₀ : Function.Surjective A.d₁) : Function.Surjective G.induced := by
  intro u
  obtain ⟨z,hz,rfl⟩ := C.represent u
  obtain ⟨x,hx,rfl⟩ := h.lift_cycle h₀ z hz
  exact ⟨B.cls x hx, G.induced_cls hx⟩

/-- The left map is injective when every two-cycle in C lifts to a two-cycle in B.
In particular it suffices that all two-cycles in C bound and three-chains lift. -/
theorem injective (h₂ : ∀ x, C.d₂ x = 0 → ∃ y, B.d₂ y = 0 ∧ G.f₂ y = x) :
    Function.Injective F.induced := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨x,hx,rfl⟩ := A.represent u
  rw [F.induced_cls, B.cls_zero] at hu
  obtain ⟨b,hb⟩ := hu
  have hz : C.d₂ (G.f₂ b) = 0 := by rw [G.comm₂,hb,h.exact₁.apply_apply_eq_zero]
  obtain ⟨v,hv,he⟩ := h₂ _ hz
  have hc : G.f₂ (b-v) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨y,hy⟩ := (h.exact₂ _).mp hc
  apply (A.cls_zero hx).mpr
  refine ⟨y,h.inj₁ ?_⟩
  rw [← F.comm₂,hy,map_sub,hb,hv,sub_zero]

end Short

namespace Chain

variable (A B : Chain)

/-- The disjoint sum of two chain complexes. -/
def prod : Chain where
  C₂ := A.C₂ × B.C₂
  C₁ := A.C₁ × B.C₁
  C₀ := A.C₀ × B.C₀
  d₂ := A.d₂.prodMap B.d₂
  d₁ := A.d₁.prodMap B.d₁
  sq x := Prod.ext (A.sq x.1) (B.sq x.2)

def fst : Map (A.prod B) A where
  f₂ := LinearMap.fst Coeff A.C₂ B.C₂
  f₁ := LinearMap.fst Coeff A.C₁ B.C₁
  f₀ := LinearMap.fst Coeff A.C₀ B.C₀
  comm₂ _ := rfl
  comm₁ _ := rfl

def snd : Map (A.prod B) B where
  f₂ := LinearMap.snd Coeff A.C₂ B.C₂
  f₁ := LinearMap.snd Coeff A.C₁ B.C₁
  f₀ := LinearMap.snd Coeff A.C₀ B.C₀
  comm₂ _ := rfl
  comm₁ _ := rfl

def split : (A.prod B).H₁ →ₗ[Coeff] A.H₁ × B.H₁ :=
  (A.fst B).induced.prod (A.snd B).induced

theorem split_bijective : Function.Bijective (A.split B) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨x,hx,rfl⟩ := (A.prod B).represent u
    have h₁ : (A.fst B).induced ((A.prod B).cls x hx) = 0 := congrArg Prod.fst hu
    have h₂ : (A.snd B).induced ((A.prod B).cls x hx) = 0 := congrArg Prod.snd hu
    rw [Map.induced_cls, A.cls_zero] at h₁
    rw [Map.induced_cls, B.cls_zero] at h₂
    obtain ⟨y,hy⟩ := h₁
    obtain ⟨z,hz⟩ := h₂
    exact ((A.prod B).cls_zero hx).mpr ⟨(y,z), Prod.ext hy hz⟩
  · rintro ⟨a,b⟩
    obtain ⟨x,hx,rfl⟩ := A.represent a
    obtain ⟨y,hy,rfl⟩ := B.represent b
    have hc : (A.prod B).d₁ (x,y) = 0 := Prod.ext hx hy
    exact ⟨(A.prod B).cls (x,y) hc,
      Prod.ext ((A.fst B).induced_cls hc) ((A.snd B).induced_cls hc)⟩

def prodEquiv : (A.prod B).H₁ ≃ₗ[Coeff] A.H₁ × B.H₁ :=
  LinearEquiv.ofBijective _ (A.split_bijective B)

end Chain

section Coordinates

variable {A B C : Chain} {V W X : Type*}
  [AddCommGroup V] [AddCommGroup W] [AddCommGroup X]
  [Module Coeff V] [Module Coeff W] [Module Coeff X]

/-- The map on homology in arbitrary linear coordinates. -/
def Map.coord (F : Map A B) (a : A.H₁ ≃ₗ[Coeff] V) (b : B.H₁ ≃ₗ[Coeff] W) :
    V →ₗ[Coeff] W :=
  b.toLinearMap.comp (F.induced.comp a.symm.toLinearMap)

@[simp] theorem Map.coord_apply (F : Map A B) (a : A.H₁ ≃ₗ[Coeff] V)
    (b : B.H₁ ≃ₗ[Coeff] W) (x : V) :
    F.coord a b x = b (F.induced (a.symm x)) := rfl

namespace Short

variable {F : Map A B} {G : Map B C} (h : Short F G)
include h

theorem exact_coord (a : A.H₁ ≃ₗ[Coeff] V) (b : B.H₁ ≃ₗ[Coeff] W)
    (c : C.H₁ ≃ₗ[Coeff] X) :
    Function.Exact (F.coord a b) (G.coord b c) := by
  intro y
  rw [Map.coord_apply, map_eq_zero_iff _ c.injective, h.exactness (b.symm y)]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨a u, by rw [Map.coord_apply,a.symm_apply_apply,hu,b.apply_symm_apply]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨a.symm x, by rw [Map.coord_apply,b.symm_apply_apply]⟩

theorem surj_coord (b : B.H₁ ≃ₗ[Coeff] W) (c : C.H₁ ≃ₗ[Coeff] X)
    (h₀ : Function.Surjective A.d₁) : Function.Surjective (G.coord b c) :=
  c.surjective.comp ((h.surjective h₀).comp b.symm.surjective)

/-- Three-chains are required only in the middle and right complexes.
Exactness at C₂ and the ability to lift three-chains suffice. -/
theorem injective_of_H₂ {U Z : Type*} [AddCommGroup U] [AddCommGroup Z]
    [Module Coeff U] [Module Coeff Z] (d : U →ₗ[Coeff] B.C₂)
    (e : Z →ₗ[Coeff] C.C₂) (p : U →ₗ[Coeff] Z)
    (sq : ∀ x, B.d₂ (d x) = 0) (comm : ∀ x, G.f₂ (d x) = e (p x))
    (hp : Function.Surjective p) (h₂ : Function.Exact e C.d₂) :
    Function.Injective F.induced := by
  apply h.injective
  intro x hx
  obtain ⟨v,rfl⟩ := (h₂ x).mp hx
  obtain ⟨u,rfl⟩ := hp v
  exact ⟨d u,sq u,comm u⟩

/-- If the first and second homology of the right-hand side vanish,
the intersection homology identifies with the direct sum of the two sides. -/
theorem bijective_left (h₁ : Function.Exact C.d₂ C.d₁)
    (h₂ : ∀ x, C.d₂ x = 0 → ∃ y, B.d₂ y = 0 ∧ G.f₂ y = x) :
    Function.Bijective F.induced := by
  have hs := C.vanishing.mpr h₁
  exact ⟨h.injective h₂, fun u => (h.exactness u).mp (hs.elim _ _)⟩

/-- A cut through an intersection with vanishing H₀ and H₁ gives a direct sum. -/
theorem bijective_right (h₀ : Function.Surjective A.d₁) (h₁ : Function.Exact A.d₂ A.d₁) :
    Function.Bijective G.induced := by
  have hs := A.vanishing.mpr h₁
  refine ⟨(injective_iff_map_eq_zero G.induced).mpr ?_, h.surjective h₀⟩
  intro u hu
  obtain ⟨x,rfl⟩ := (h.exactness u).mp hu
  rw [hs.elim x 0, map_zero]

end Short
end Coordinates

namespace Short

variable {A W J C : Chain} {F : Map A (W.prod J)} {G : Map (W.prod J) C}
  (h : Short F G)
include h

/-- The middle homology written in the coordinates of the two pieces. -/
theorem exact_prod :
    Function.Exact ((W.prodEquiv J).toLinearMap.comp F.induced)
      (G.induced.comp (W.prodEquiv J).symm.toLinearMap) :=
  h.exact_coord (LinearEquiv.refl _ _) (W.prodEquiv J) (LinearEquiv.refl _ _)

theorem surj_prod (h₀ : Function.Surjective A.d₁) :
    Function.Surjective (G.induced.comp (W.prodEquiv J).symm.toLinearMap) :=
  (h.surjective h₀).comp (W.prodEquiv J).symm.surjective

/-- The isomorphism for an acyclic gluing surface. -/
def cutEquiv (h₀ : Function.Surjective A.d₁) (h₁ : Function.Exact A.d₂ A.d₁) :
    (W.H₁ × J.H₁) ≃ₗ[Coeff] C.H₁ :=
  (W.prodEquiv J).symm.trans (LinearEquiv.ofBijective G.induced (h.bijective_right h₀ h₁))

/-- The isomorphism used for the projection onto the exterior kernel. -/
def splitEquiv (h₁ : Function.Exact C.d₂ C.d₁)
    (h₂ : ∀ x, C.d₂ x = 0 → ∃ y, (W.prod J).d₂ y = 0 ∧ G.f₂ y = x) :
    A.H₁ ≃ₗ[Coeff] W.H₁ × J.H₁ :=
  (LinearEquiv.ofBijective F.induced (h.bijective_left h₁ h₂)).trans (W.prodEquiv J)

end Short

end
end WildKnot.MV
