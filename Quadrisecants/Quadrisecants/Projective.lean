import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The universal crossed map and projectivity in Section 4

We use a generators-and-relations model for the universal module.
For the paper, R is the group ring of Π and ρ is G → Π followed by
the canonical monoid map Π → R. Nothing requires ρ to be injective.

The input from cohomology is `LiftsModuloPrincipal`. Its definition
involves crossed maps into coefficient modules and their reduction
modulo principal maps. The universal module does not occur in that input.
-/

namespace Quadrisecants.Projective

noncomputable section

universe u v

variable {R : Type u} [Ring R] {G : Type v} [Group G]
variable {M N E : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup E] [Module R E]

/-- Crossed maps for the left action given by ρ. -/
def Crossed (ρ : G →* R) (f : G → M) : Prop :=
  ∀ g h, f (g * h) = f g + ρ g • f h

/-- The principal crossed map associated to m. -/
def principal (ρ : G →* R) (m : M) (g : G) : M := (ρ g - 1) • m

theorem crossed_principal (ρ : G →* R) (m : M) : Crossed ρ (principal ρ m) := by
  intro g h
  have heq : ρ (g * h) - 1 = ρ g - 1 + ρ g * (ρ h - 1) := by
    rw [map_mul, mul_sub, mul_one, add_comm, sub_add_sub_cancel]
  simp only [principal, heq, add_smul, mul_smul]

theorem Crossed.sub {ρ : G →* R} {f g : G → M} (hf : Crossed ρ f) (hg : Crossed ρ g) :
    Crossed ρ (fun x => f x - g x) := by
  intro x y
  dsimp only
  rw [hf x y, hg x y, add_sub_add_comm, smul_sub]

theorem Crossed.map {ρ : G →* R} {f : G → M} (hf : Crossed ρ f) (q : M →ₗ[R] N) :
    Crossed ρ (fun g => q (f g)) := by
  intro g h
  dsimp only
  rw [hf g h, map_add, map_smul]

/-- The scalar correction needed after lifting the class of a crossed map.
Surjectivity lifts the one element n, giving an exact crossed lift. -/
theorem correct_principal {ρ : G →* R} (q : E →ₗ[R] N) (hq : Function.Surjective q)
    {f : G → N} {z : G → E} (hz : Crossed ρ z)
    (n : N) (hn : ∀ g, q (z g) = f g + principal ρ n g) :
    ∃ y : G → E, Crossed ρ y ∧ ∀ g, q (y g) = f g := by
  obtain ⟨e, he⟩ := hq n
  refine ⟨fun g => z g - principal ρ e g, hz.sub (crossed_principal ρ e), ?_⟩
  intro g
  rw [map_sub, hn g, principal, principal, map_smul, he, add_sub_cancel_right]

/-! ## The universal crossed map -/

/-- Relation [gh] - ([g] + ρ(g) [h]) in the free left module on G. -/
def relation (ρ : G →* R) (p : G × G) : G →₀ R :=
  Finsupp.single (p.1 * p.2) 1 -
    (Finsupp.single p.1 1 + ρ p.1 • Finsupp.single p.2 1)

/-- All finite left linear combinations of the defining relations. -/
def relations (ρ : G →* R) : Submodule R (G →₀ R) :=
  Submodule.span R (Set.range (relation ρ))

/-- The module representing crossed maps for the given action. -/
abbrev PG (ρ : G →* R) := (G →₀ R) ⧸ relations ρ

/-- The universal generator d(g). -/
def d (ρ : G →* R) (g : G) : PG ρ := (relations ρ).mkQ (Finsupp.single g 1)

theorem crossed_d (ρ : G →* R) : Crossed ρ (d ρ) := by
  intro g h
  apply sub_eq_zero.mp
  rw [d, d, d, ← map_smul, ← map_add, ← map_sub, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨(g, h), rfl⟩

theorem relations_le_ker {ρ : G →* R} {f : G → M} (hf : Crossed ρ f) :
    relations ρ ≤ (Finsupp.linearCombination R f).ker := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨g, h⟩, rfl⟩
  apply LinearMap.mem_ker.mpr
  simp only [relation, map_sub, map_add, map_smul, Finsupp.linearCombination_single,
    one_smul, hf g h, sub_self]

/-- Any crossed map extends to an R-linear map from the quotient. -/
def desc {ρ : G →* R} (f : G → M) (hf : Crossed ρ f) : PG ρ →ₗ[R] M :=
  (relations ρ).liftQ (Finsupp.linearCombination R f) (relations_le_ker hf)

@[simp] theorem desc_d {ρ : G →* R} (f : G → M) (hf : Crossed ρ f) (g : G) :
    desc f hf (d ρ g) = f g := by
  rw [desc, d, Submodule.mkQ_apply, Submodule.liftQ_apply,
    Finsupp.linearCombination_single, one_smul]

/-- Equality on the universal generators determines a linear map. -/
theorem hom_ext {ρ : G →* R} {f g : PG ρ →ₗ[R] M}
    (h : ∀ x, f (d ρ x) = g (d ρ x)) : f = g := by
  apply Submodule.linearMap_qext
  apply Finsupp.lhom_ext
  intro x r
  have he : Finsupp.single x r = r • (Finsupp.single x 1 : G →₀ R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul, map_smul]
  exact congrArg (fun z => r • z) (h x)

/-- The full universal property, with no hypothesis on degree-one cohomology. -/
def homEquiv (ρ : G →* R) (M : Type*) [AddCommGroup M] [Module R M] :
    (PG ρ →ₗ[R] M) ≃ {f : G → M // Crossed ρ f} where
  toFun t := ⟨fun g => t (d ρ g), (crossed_d ρ).map t⟩
  invFun f := desc f.val f.property
  left_inv _ := hom_ext fun g => desc_d _ _ g
  right_inv _ := Subtype.ext (funext fun g => desc_d _ _ g)

/-- The boundary map of the rank argument. -/
def boundary (ρ : G →* R) : PG ρ →ₗ[R] R :=
  desc (principal ρ (1 : R)) (crossed_principal ρ 1)

@[simp] theorem boundary_d (ρ : G →* R) (g : G) :
    boundary ρ (d ρ g) = ρ g - 1 := by
  rw [boundary, desc_d, principal, smul_eq_mul, mul_one]

/-! ## The projectivity criterion -/

/-- The degree-one input. For every surjective coefficient map q and
every crossed f, there is a crossed z whose image differs from f by
one principal map. Both coefficient modules can have arbitrary dimension. -/
def LiftsModuloPrincipal (ρ : G →* R) : Prop :=
  ∀ {E N : Type (max u v)} [AddCommGroup E] [AddCommGroup N]
    [Module R E] [Module R N] (q : E →ₗ[R] N), Function.Surjective q →
    ∀ f : G → N, Crossed ρ f →
      ∃ z : G → E, Crossed ρ z ∧ ∃ n : N, ∀ g, q (z g) = f g + principal ρ n g

/-- Lift a linear map after correcting its values on the generators. -/
theorem lift_linear {ρ : G →* R} {E N : Type (max u v)}
    [AddCommGroup E] [AddCommGroup N] [Module R E] [Module R N]
    (h : LiftsModuloPrincipal ρ) (q : E →ₗ[R] N) (t : PG ρ →ₗ[R] N)
    (hq : Function.Surjective q) :
    ∃ s : PG ρ →ₗ[R] E, q.comp s = t := by
  obtain ⟨z, hz, n, hn⟩ := h q hq _ ((crossed_d ρ).map t)
  obtain ⟨y, hy, he⟩ := correct_principal q hq hz n hn
  refine ⟨desc y hy, hom_ext fun g => ?_⟩
  rw [LinearMap.comp_apply, desc_d]
  exact he g

/-- The degree-one input suffices for projectivity of the presented module. -/
theorem projective_of_lifts {ρ : G →* R} (h : LiftsModuloPrincipal ρ) :
    Module.Projective R (PG ρ) :=
  Module.Projective.of_lifting_property (fun q t hq => lift_linear h q t hq)

/-- Conversely, a projective universal module gives exact crossed lifts. -/
theorem exact_lift_of_projective {ρ : G →* R} [Module.Projective R (PG ρ)]
    (q : E →ₗ[R] N) (hq : Function.Surjective q) (f : G → N) (hf : Crossed ρ f) :
    ∃ z : G → E, Crossed ρ z ∧ ∀ g, q (z g) = f g := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q (desc f hf) hq
  refine ⟨_, (crossed_d ρ).map s, fun g => ?_⟩
  exact (DFunLike.congr_fun hs (d ρ g)).trans (desc_d f hf g)

theorem projective_iff_lifts (ρ : G →* R) :
    Module.Projective R (PG ρ) ↔ LiftsModuloPrincipal ρ := by
  refine ⟨fun hp => ?_, projective_of_lifts⟩
  intro E N _ _ _ _ q hq f hf
  obtain ⟨z, hz, he⟩ := exact_lift_of_projective q hq f hf
  refine ⟨z, hz, 0, fun g => ?_⟩
  rw [he, principal, smul_zero, add_zero]

/-- A section into the free module on G, with explicit projection. -/
theorem exists_section {ρ : G →* R} (h : LiftsModuloPrincipal ρ) :
    ∃ σ : PG ρ →ₗ[R] (G →₀ R), (relations ρ).mkQ.comp σ = LinearMap.id := by
  let _ := projective_of_lifts h
  exact Module.projective_lifting_property (relations ρ).mkQ LinearMap.id
    (relations ρ).mkQ_surjective

/-! ## Free coordinates for Section 4.2 -/

variable {J k : Type*} [Ring k]

/-- Extend the boundary map to the free module using the quotient projection. -/
def freeBoundary (ρ : G →* R) : (G →₀ R) →ₗ[R] R :=
  (boundary ρ).comp (relations ρ).mkQ

theorem freeBoundary_single (ρ : G →* R) (g : G) :
    freeBoundary ρ (Finsupp.single g 1) = ρ g - 1 := boundary_d ρ g

theorem freeBoundary_section {ρ : G →* R} {σ : PG ρ →ₗ[R] (G →₀ R)}
    (hs : (relations ρ).mkQ.comp σ = LinearMap.id) (g : G) :
    freeBoundary ρ (σ (d ρ g)) = ρ g - 1 := by
  have hsg : (relations ρ).mkQ (σ (d ρ g)) = d ρ g := DFunLike.congr_fun hs _
  rw [freeBoundary, LinearMap.comp_apply, hsg, boundary_d]

/-- Subtract principal maps so the original forms vanish on the subgroup,
then adjoin all coordinates of the complementary projection. -/
def adjoinedForms {ρ : G →* R} (σ : PG ρ →ₗ[R] (G →₀ R))
    (f : J → G → R) (hf : ∀ j, Crossed ρ (f j)) (n : J → R) :
    (J ⊕ G) → (G →₀ R) →ₗ[R] R :=
  Sum.elim
    (fun j => (desc _ ((hf j).sub (crossed_principal ρ (n j)))).comp (relations ρ).mkQ)
    (fun l => (Finsupp.lapply l).comp (LinearMap.id - σ.comp (relations ρ).mkQ))

theorem adjoinedForms_vanish {ρ : G →* R} {σ : PG ρ →ₗ[R] (G →₀ R)}
    (hs : (relations ρ).mkQ.comp σ = LinearMap.id)
    (f : J → G → R) (hf : ∀ j, Crossed ρ (f j)) (n : J → R)
    (g : G) (hg : ∀ j, f j g = principal ρ (n j) g) (a : J ⊕ G) :
    adjoinedForms σ f hf n a (σ (d ρ g)) = 0 := by
  have hsg : (relations ρ).mkQ (σ (d ρ g)) = d ρ g := DFunLike.congr_fun hs _
  cases a with
  | inl j =>
    simp only [adjoinedForms, Sum.elim_inl, LinearMap.comp_apply, hsg, desc_d, hg j, sub_self]
  | inr l =>
    simp only [adjoinedForms, Sum.elim_inr, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hsg, sub_self, map_zero]

/-- Augmentation turns a crossed map into an additive character.
The scalar action in the codomain is trivial. -/
theorem crossed_augment {ρ : G →* R} (ε : R →+* k) (hε : ∀ g, ε (ρ g) = 1)
    {f : G → R} (hf : Crossed ρ f) :
    Crossed (1 : G →* k) (fun g => ε (f g)) := by
  intro g h
  simp only [hf g h, smul_eq_mul, map_add, map_mul, hε, MonoidHom.one_apply]

/-- The augmented j-th form, evaluated on the universal module for
the trivial action. It uses the original, uncorrected crossed map. -/
def augmentedForm {ρ : G →* R} (ε : R →+* k) (hε : ∀ g, ε (ρ g) = 1)
    {f : G → R} (hf : Crossed ρ f) : PG (1 : G →* k) →ₗ[k] k :=
  desc _ (crossed_augment ε hε hf)

/-- The map from the trivial-action universal module obtained by
augmenting the free coordinates of a section on universal generators. -/
def augmentedSection {ρ : G →* R} (ε : R →+* k) (hε : ∀ g, ε (ρ g) = 1)
    (σ : PG ρ →ₗ[R] (G →₀ R)) : PG (1 : G →* k) →ₗ[k] (G →₀ k) :=
  desc (fun g => (σ (d ρ g)).mapRange ε (map_zero ε)) (by
    intro g h
    apply Finsupp.ext
    intro i
    simp only [crossed_d ρ g h, map_add, map_smul, Finsupp.mapRange_apply, Finsupp.add_apply,
      Finsupp.smul_apply, smul_eq_mul, map_mul, hε, MonoidHom.one_apply])

theorem augmentedSection_d {ρ : G →* R} (ε : R →+* k) (hε : ∀ g, ε (ρ g) = 1)
    (σ : PG ρ →ₗ[R] (G →₀ R)) (g : G) :
    augmentedSection ε hε σ (d (1 : G →* k) g) =
      (σ (d ρ g)).mapRange ε (map_zero ε) := by
  unfold augmentedSection
  exact desc_d _ _ g

/-- The first family of basis identities for the augmented kernel.
The principal correction disappears after augmentation. -/
theorem adjoinedForms_inl {ρ : G →* R} (ε : R →+* k) (hε : ∀ g, ε (ρ g) = 1)
    (σ : PG ρ →ₗ[R] (G →₀ R)) (f : J → G → R) (hf : ∀ j, Crossed ρ (f j))
    (n : J → R) (g : G) (j : J) :
    ε (adjoinedForms σ f hf n (.inl j) (Finsupp.single g 1)) =
      augmentedForm ε hε (hf j) (d (1 : G →* k) g) := by
  change ε (desc _ ((hf j).sub (crossed_principal ρ (n j))) (d ρ g)) = _
  rw [augmentedForm, desc_d, desc_d]
  simp only [principal, smul_eq_mul, map_sub, map_mul, hε, map_one, sub_self, zero_mul, sub_zero]

/-- The other family of basis identities is the coordinate description
of identity minus the augmented section followed on the right by projection. -/
theorem adjoinedForms_inr {ρ : G →* R} (ε : R →+* k) (hε : ∀ g, ε (ρ g) = 1)
    (σ : PG ρ →ₗ[R] (G →₀ R)) (f : J → G → R) (hf : ∀ j, Crossed ρ (f j))
    (n : J → R) (g l : G) :
    ε (adjoinedForms σ f hf n (.inr l) (Finsupp.single g 1)) =
      ((Finsupp.single g 1 : G →₀ k) - augmentedSection ε hε σ (d (1 : G →* k) g)) l := by
  change ε (((Finsupp.single g 1 : G →₀ R) - σ (d ρ g)) l) = _
  rw [augmentedSection_d, Finsupp.sub_apply, Finsupp.sub_apply, map_sub, Finsupp.mapRange_apply]
  have he := Finsupp.mapRange_single (f := ε) (hf := map_zero ε) (a := g) (b := 1)
  rw [map_one] at he
  rw [← he, Finsupp.mapRange_apply]

/-- A nonzero value on an additive character detects a coordinate with
nonzero augmentation. For the paper, χ is linking composed with ρ,
viewed in the rationals. This argument needs no augmentation of the
ambient division ring. -/
theorem exists_nonzero_coordinate {ρ : G →* R} {σ : PG ρ →ₗ[R] (G →₀ R)}
    (hs : (relations ρ).mkQ.comp σ = LinearMap.id)
    (ε : R →+* k) (hε : ∀ g, ε (ρ g) = 1) (χ : G → k)
    (hχ : ∀ g h, χ (g * h) = χ g + χ h) {a : G} (ha : χ a ≠ 0) :
    ∃ i : G, ε (σ (d ρ a) i) ≠ 0 := by
  let _ : Module R k := Module.compHom k ε
  have hc : Crossed ρ χ := by
    intro g h
    change χ (g * h) = χ g + ε (ρ g) * χ h
    rw [hχ, hε, one_mul]
  let t := (desc χ hc).comp (relations ρ).mkQ
  let x := σ (d ρ a)
  have hx : t x = χ a := by
    have hsa : (relations ρ).mkQ x = d ρ a := DFunLike.congr_fun hs _
    rw [show t = (desc χ hc).comp (relations ρ).mkQ from rfl,
      LinearMap.comp_apply, hsa, desc_d]
  by_contra hall
  have hz (i : G) : ε (x i) = 0 := by
    by_contra hi
    exact hall ⟨i, hi⟩
  apply ha
  rw [← hx, ← Finsupp.sum_single x, map_finsuppSum, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i _
  have he : Finsupp.single i (x i) = x i • (Finsupp.single i 1 : G →₀ R) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [he, map_smul]
  change ε (x i) * t (Finsupp.single i 1) = 0
  rw [hz, zero_mul]

end

end Quadrisecants.Projective
