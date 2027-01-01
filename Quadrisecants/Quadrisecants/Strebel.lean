import Quadrisecants.LocalIndicable
import Quadrisecants.TranslateRow
import Quadrisecants.CosetRetract
import Quadrisecants.LaurentBlocks

/-!
# Matrix injectivity for locally indicable groups

A nonzero kernel row would produce one with strictly fewer elements in
the union of its supports. In each step the group, the finite row index,
and the arbitrary output index may all change. This proof uses no
division ring extension.
-/

namespace Quadrisecants.SupportDrop

noncomputable section

open Quadrisecants.Rank Quadrisecants.CosetRetract
open scoped Classical

universe u v w

variable {K : Type*} [Field K]

/-- If the input is supported in a subgroup, retracting the matrix
entries to that subgroup preserves both the equations and the scalar
injectivity criterion. Normality is not required. -/
theorem subgroup_step {G : Type w} [Group G] {I : Type u} {J : Type v}
    [Fintype I] (L : Subgroup G)
    (T : I → J → MonoidAlgebra K G)
    (hT : ∀ u : I → K, (∀ j, ∑ i, u i * augmentation (T i j) = 0) → u = 0)
    (v : I → MonoidAlgebra K G) (hs : ∀ g ∈ rowSupport v, g ∈ L)
    (he : ∀ j, ∑ i, v i * T i j = 0) :
    ∃ (B : I → J → MonoidAlgebra K L) (w : I → MonoidAlgebra K L),
      (∀ u : I → K, (∀ j, ∑ i, u i * augmentation (B i j) = 0) → u = 0) ∧
      (∀ j, ∑ i, w i * B i j = 0) ∧
      (∀ g : L, g ∈ rowSupport w ↔ (g : G) ∈ rowSupport v) ∧
      (rowSupport w).card = (rowSupport v).card := by
  let w := fun i => r L (v i)
  have h (i : I) (g : G) (hg : g ∈ (v i).coeff.support) : g ∈ L :=
    hs g ((mem_rowSupport _ _).mpr ⟨i, Finsupp.mem_support_iff.mp hg⟩)
  have hm (g : L) : g ∈ rowSupport w ↔ (g : G) ∈ rowSupport v := by
    simp only [mem_rowSupport, w, coeff_r_of_supported L _ (h _)]
  refine ⟨fun i j => r L (T i j), w, ?_, ?_, hm, ?_⟩
  · simpa only [augmentation_r] using hT
  · intro j
    have ha := congrArg (r L) (he j)
    rw [map_sum, map_zero] at ha
    refine Eq.trans (Finset.sum_congr rfl ?_) ha
    intro i _
    exact (r_mul_of_supported L _ _ (h i)).symm
  · apply Finset.card_bij (fun (g : L) _ => (g : G))
    · exact fun g hg => (hm g).mp hg
    · exact fun _ _ _ _ e => Subtype.ext e
    · intro g hg
      exact ⟨⟨g, hs _ hg⟩, (hm _).mpr hg, rfl⟩

/-- Strong induction on the cardinality of the whole group support. -/
theorem row_detects_aux (n : ℕ) :
    ∀ {G : Type w} [Group G] {I : Type u} {J : Type v} [Fintype I],
      LocallyIndicable G → ∀ T : I → J → MonoidAlgebra K G,
      (∀ u : I → K, (∀ j, ∑ i, u i * augmentation (T i j) = 0) → u = 0) →
      ∀ v : I → MonoidAlgebra K G, (∀ j, ∑ i, v i * T i j = 0) →
      (rowSupport v).card = n → v = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G _ I J _ hi T hT v he hc
    by_contra hv
    obtain ⟨w, _, hw, h1, hcard, hne⟩ := normalize_row T hT v hv he
    let L := Subgroup.closure (rowSupport w : Set G)
    have hs (g : G) (hg : g ∈ rowSupport w) : g ∈ L := Subgroup.subset_closure hg
    obtain ⟨B, y, hB, hy, hm, hd⟩ := subgroup_step L T hT w hs hw
    obtain ⟨l, hl, a, ha, b, hb, hab⟩ := hi.closure_heights h1 hne
    have hocc : ∃ a ∈ rowSupport y, ∃ b ∈ rowSupport y, l a ≠ l b :=
      ⟨a, (hm a).mpr ha, b, (hm b).mpr hb, hab⟩
    have hy0 : y ≠ 0 := by
      intro h
      obtain ⟨i, hia⟩ := (mem_rowSupport y a).mp ((hm a).mpr ha)
      exact hia (by rw [h]; rfl)
    obtain ⟨s⟩ := reps_nonempty hl (rowSupport y)
    let D := (rowSupport y).image l
    have hD (g : L) (hg : g ∈ rowSupport y) : l g ∈ D := Finset.mem_image_of_mem l hg
    have hx (q : J × Multiplicative ℤ) :
        ∑ p, s.stack D y p * s.blocks D B p q = 0 := by
      rw [s.stack_product D y hD B q, hy, map_zero]
    have hlt : (rowSupport (s.stack D y)).card < n :=
      (s.stack_support_lt y D hocc).trans_eq (hd.trans (hcard.trans hc))
    exact s.stack_ne_zero D y hD hy0 (ih _ hlt ((hi.subgroup L).subgroup l.ker)
      (s.blocks D B) (s.blocks_detect D B hB) (s.stack D y) hx rfl)

/-- For a locally indicable group over a field, injectivity of the
augmented equations on finite rows implies injectivity before augmentation. -/
theorem row_detects {G : Type w} [Group G] {I : Type u} {J : Type v} [Fintype I]
    (hi : LocallyIndicable G) (T : I → J → MonoidAlgebra K G)
    (hT : ∀ u : I → K, (∀ j, ∑ i, u i * augmentation (T i j) = 0) → u = 0)
    (v : I → MonoidAlgebra K G) (hv : ∀ j, ∑ i, v i * T i j = 0) : v = 0 :=
  row_detects_aux (rowSupport v).card hi T hT v hv rfl

/-- The finite matrix criterion used in the local image argument. -/
theorem detects {G : Type w} [Group G] (hi : LocallyIndicable G) :
    LocalImage.DetectsInjectivity.{u,v} (augmentation (k := K) (P := G)).toRingHom :=
  LaurentBlocks.detects_of_rows _ (fun {_ _} _ A hA x hx => row_detects hi A hA x hx)

section Endpoint

open Quadrisecants.Projective

variable {G H J : Type*} [Group G] [Group H]

theorem augmentation_action (φ : H →* G) (g : H) :
    (augmentation (k := K) (P := G)).toRingHom
      (((MonoidAlgebra.of K G).comp φ) g) = 1 := by
  change MonoidAlgebra.lift K K G (1 : G →* K) (MonoidAlgebra.of K G (φ g)) = 1
  rw [MonoidAlgebra.lift_of, MonoidHom.one_apply]

/-- Endpoint conclusion using local indicability only as a group hypothesis.
The cohomological inputs are lifts modulo principal maps, the restriction
formulas, and separation by the augmented classes. -/
theorem endpoint_image (hi : LocallyIndicable G) (φ : H →* G)
    (hlift : LiftsModuloPrincipal ((MonoidAlgebra.of K G).comp φ))
    (A : Subgroup H) (f : J → H → MonoidAlgebra K G)
    (hf : ∀ j, Crossed ((MonoidAlgebra.of K G).comp φ) (f j))
    (hA : ∀ j, ∃ n : MonoidAlgebra K G, ∀ a ∈ A,
      f j a = principal ((MonoidAlgebra.of K G).comp φ) n a)
    (hr : Module.rank K (LinearMap.pi (fun j =>
      augmentedForm (augmentation (k := K) (P := G)).toRingHom
        (augmentation_action φ) (hf j))).ker = 0) :
    A.map φ = ⊥ := by
  have hz := LocalImage.trivial_of_rank_zero (augmentation_action φ)
    (detects hi) hlift A f hf hA hr
  apply eq_bot_iff.mpr
  intro g hg
  obtain ⟨a, ha, rfl⟩ := Subgroup.mem_map.mp hg
  rw [Subgroup.mem_bot]
  apply MonoidAlgebra.of_injective (R := K)
  rw [map_one]
  exact hz a ha

end Endpoint

end

end Quadrisecants.SupportDrop
