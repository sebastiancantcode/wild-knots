import Quadrisecants.SupportDrop
import Mathlib.GroupTheory.Finiteness

namespace Quadrisecants.SupportDrop

/-- Every nontrivial finitely generated subgroup maps onto the infinite cyclic group. -/
def LocallyIndicable (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Nontrivial H →
    ∃ f : H →* Multiplicative ℤ, Function.Surjective f

variable {G : Type*} [Group G]

theorem LocallyIndicable.of_injective {K : Type*} [Group K] (hG : LocallyIndicable G)
    {i : K →* G} (hi : Function.Injective i) : LocallyIndicable K := by
  intro H hH hn
  let e := H.equivMapOfInjective i hi
  have fg : (H.map i).FG := by
    obtain ⟨A, hA, hf⟩ := H.fg_iff.mp hH
    exact (H.map i).fg_iff.mpr ⟨i '' A, by rw [← i.map_closure, hA], hf.image i⟩
  obtain ⟨f, hf⟩ := hG (H.map i) fg e.injective.nontrivial
  exact ⟨f.comp e.toMonoidHom, hf.comp e.surjective⟩

theorem LocallyIndicable.subgroup (hG : LocallyIndicable G) (H : Subgroup G) :
    LocallyIndicable H :=
  hG.of_injective H.subtype_injective

/-- Some generator has nonidentity height, since otherwise the entire
generated subgroup would lie in the kernel. -/
theorem LocallyIndicable.closure_height (hG : LocallyIndicable G) {S : Finset G}
    (hne : ∃ g ∈ S, g ≠ 1) :
    ∃ f : Subgroup.closure (S : Set G) →* Multiplicative ℤ, Function.Surjective f ∧
      ∃ x : Subgroup.closure (S : Set G), (x : G) ∈ S ∧ f x ≠ 1 := by
  let H := Subgroup.closure (S : Set G)
  have fg : H.FG := H.fg_iff.mpr ⟨S, rfl, S.finite_toSet⟩
  obtain ⟨g, hg, hg1⟩ := hne
  have hn : Nontrivial H :=
    ⟨⟨⟨g, Subgroup.subset_closure hg⟩, 1, fun e => hg1 (congrArg Subtype.val e)⟩⟩
  obtain ⟨f, hf⟩ := hG H fg hn
  refine ⟨f, hf, ?_⟩
  by_contra h
  have hker : (⊤ : Subgroup H) ≤ f.ker := by
    rw [← Subgroup.closure_preimage_eq_top (S : Set G), Subgroup.closure_le]
    intro x hx
    exact MonoidHom.mem_ker.mpr (by_contra fun hne => h ⟨x, hx, hne⟩)
  obtain ⟨z, hz⟩ := exists_ne (1 : Multiplicative ℤ)
  obtain ⟨x, rfl⟩ := hf z
  exact hz (MonoidHom.mem_ker.mp (hker (Subgroup.mem_top x)))

/-- When the support contains the identity, the height separates two
support elements, as required by `Reps.card_image_lt`. -/
theorem LocallyIndicable.closure_heights (hG : LocallyIndicable G) {S : Finset G}
    (h1 : 1 ∈ S) (hne : ∃ g ∈ S, g ≠ 1) :
    ∃ f : Subgroup.closure (S : Set G) →* Multiplicative ℤ, Function.Surjective f ∧
      ∃ x : Subgroup.closure (S : Set G), (x : G) ∈ S ∧
      ∃ y : Subgroup.closure (S : Set G), (y : G) ∈ S ∧ f x ≠ f y := by
  obtain ⟨f, hf, x, hx, hx1⟩ := hG.closure_height hne
  exact ⟨f, hf, x, hx, 1, h1, by rwa [map_one]⟩

end Quadrisecants.SupportDrop
