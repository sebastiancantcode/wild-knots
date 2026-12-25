module

public import WildKnot.CutComparisonOrbit
public import WildKnot.SingularRetraction
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# From a controlled deformation to the unpunctured relative fillings

The deformation is defined only on the lifted neighborhood. For a given
finite singular chain we extend its restriction to the compact carrier
of that chain into the ambient vector space. This permits the use of
the ordinary singular prism without an extension assumption on the
neighborhood. No information about the knot is used here.
-/

open Set
namespace WildKnot.Cut
noncomputable section
open Orbit Singular

/-- A homotopy into the graph preserving it setwise. The loss bound
controls only downward displacement during the homotopy. -/
structure GraphRetract (H G : Set Space) (δ : ℝ) where
  subset : G ⊆ H
  hom : C(unitInterval × H,H)
  start : ∀ p : H, hom (0,p) = p
  finish : ∀ p : H, (hom (1,p)).val ∈ G
  stable : ∀ t (p : H), p.val ∈ G → (hom (t,p)).val ∈ G
  height : ∀ t (p : H), p.val.1 ≤ (hom (t,p)).val.1 + δ

namespace GraphRetract

variable {H G S A : Set Space} {δ : ℝ} {n : ℕ}

/-- Each finite chain in a subset admits a compact carrier in that subset. -/
theorem compact_carrier {x : Chain E n} (hx : x ∈ diskChains.onSet n A) :
    ∃ S : Set Space, IsCompact S ∧ S ⊆ A ∧ x ∈ diskChains.onSet n S := by
  let K : Set E := ⋃ σ ∈ x.support, σ.val '' Cut.slice n
  have hk : IsCompact K := x.support.finite_toSet.isCompact_biUnion fun σ _ =>
    (compact_slice n).image σ.cont
  have hs : K ⊆ diskIncl '' A := by
    intro e he
    obtain ⟨σ,hσ,u,hu,rfl⟩ := mem_iUnion₂.mp he
    exact hx σ hσ u hu
  have he : diskIncl '' (diskIncl ⁻¹' K) = K :=
    Set.image_preimage_eq_of_subset (hs.trans (Set.image_subset_range _ _))
  refine ⟨diskIncl ⁻¹' K,diskIncl_embedding.isCompact_iff.mpr (by rw [he];exact hk),?_,?_⟩
  · have h := preimage_mono (f := diskIncl) hs
    rwa [Set.preimage_image_eq _ diskIncl.injective] at h
  · change x ∈ onSet n (diskIncl '' (diskIncl ⁻¹' K))
    rw [he]
    exact fun σ hσ u hu => mem_iUnion₂.mpr ⟨σ,hσ,u,hu,rfl⟩

/-- A pushforward that is the identity on a supporting set fixes the chain. -/
theorem push_fixed (f : C(E,E)) {U : Set E} (hf : ∀ p ∈ U, f p = p)
    {x : Chain E n} (hx : x ∈ onSet n U) : push f n x = x := by
  change push f n x = (LinearMap.id : Chain E n →ₗ[ℚ] Chain E n) x
  apply sub_eq_zero.mp
  change x ∈ LinearMap.ker (push f n - LinearMap.id)
  have h : push f n x - x ∈ (⊥ : Submodule ℚ (Chain E n)) := by
    change (push f n - LinearMap.id : Chain E n →ₗ[ℚ] Chain E n) x ∈ _
    apply gen_induction _ _ _ hx
    intro σ hσ
    rw [Submodule.mem_bot,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero,push_gen]
    apply congrArg gen
    apply ordinary.injective
    rw [mapSimplex,Equiv.apply_symm_apply]
    apply ContinuousMap.ext
    intro u
    exact hf _ (hσ _ u.property)
  exact h

variable (D : GraphRetract H G δ)

/-- Extend only over the compact parameter space being used, with no
requirement that the extension outside it preserve the neighborhood. -/
theorem ambient (hS : IsCompact S) (hs : S ⊆ H) :
    ∃ R : C(ℝ × E,E), ∀ t : unitInterval, ∀ p : Space, ∀ h : p ∈ S,
      R (t.val,diskIncl p) = diskIncl (D.hom (t,⟨p,hs h⟩)).val := by
  let : TietzeExtension ℂ := .of_homeo Complex.equivRealProdCLM.toHomeomorph
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let e : unitInterval × S → ℝ × E := fun p => (p.1.val,diskIncl p.2.val)
  have ec : Continuous e :=
    (continuous_subtypeVal.comp continuous_fst).prodMk
      (diskIncl_embedding.continuous.comp (continuous_subtypeVal.comp continuous_snd))
  have ei : Function.Injective e := by
    intro p q h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Subtype.ext (diskIncl.injective (congrArg Prod.snd h)))
  let i : unitInterval × S → unitInterval × H := fun p => (p.1,⟨p.2.val,hs p.2.property⟩)
  have ic : Continuous i := continuous_fst.prodMk
    ((continuous_subtypeVal.comp continuous_snd).subtype_mk _)
  let f : C(unitInterval × S,E) := ⟨fun p => diskIncl (D.hom (i p)).val,
    diskIncl_embedding.continuous.comp (continuous_subtypeVal.comp (D.hom.continuous.comp ic))⟩
  obtain ⟨R,hr⟩ := ContinuousMap.exists_extension' (ec.isClosedEmbedding ei) f
  exact ⟨R,fun t p h => congrFun hr (t,⟨p,h⟩)⟩

include D

/-- After lowering the cut by the permitted height drop, the inclusion
of pairs induces zero on relative singular homology, in every degree. -/
theorem kills_loss (n : ℕ) (a : ℝ) :
    diskChains.Kills n (upper (a+δ) ∩ H) (upper (a+δ) ∩ G) (upper a ∩ H) (upper a ∩ G) := by
  intro x hx hdx
  change Chain E (n+1) at x
  obtain ⟨S,hS,hs,hxS⟩ := compact_carrier hx
  obtain ⟨R,hr⟩ := D.ambient hS (hs.trans inter_subset_right)
  have start : ∀ p ∈ diskIncl '' S, atTime R 0 p = p := by
    rintro _ ⟨p,hp,rfl⟩
    change R ((0 : unitInterval).val,diskIncl p) = _
    rw [hr (0 : unitInterval) p hp,D.start]
  have above (t : unitInterval) (p : Space) (hp : p ∈ S) :
      (D.hom (t,⟨p,(hs hp).2⟩)).val ∈ upper a := by
    change a < (D.hom (t,⟨p,(hs hp).2⟩)).val.1
    linarith [D.height t ⟨p,(hs hp).2⟩,show a + δ < p.1 from (hs hp).1]
  have stays : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime R t) (diskIncl '' S)
      (diskIncl '' (upper a ∩ H)) := by
    rintro t ht _ ⟨p,hp,rfl⟩
    exact ⟨_,⟨above ⟨t,ht⟩ p hp,(D.hom _).property⟩,(hr ⟨t,ht⟩ p hp).symm⟩
  have ends : MapsTo (atTime R 1) (diskIncl '' S) (diskIncl '' (upper a ∩ G)) := by
    rintro _ ⟨p,hp,rfl⟩
    exact ⟨_,⟨above 1 p hp,D.finish _⟩,(hr 1 p hp).symm⟩
  have staysG : ∀ t ∈ Icc (0:ℝ) 1, MapsTo (atTime R t) (diskIncl '' (S ∩ G))
      (diskIncl '' (upper a ∩ G)) := by
    rintro t ht _ ⟨p,⟨hp,hg⟩,rfl⟩
    exact ⟨_,⟨above ⟨t,ht⟩ p hp,D.stable _ _ hg⟩,(hr ⟨t,ht⟩ p hp).symm⟩
  have hd : diskChains.d n x ∈ diskChains.onSet n (S ∩ G) := by
    rw [diskChains.inter,AddSubgroup.mem_inf]
    exact ⟨boundary_mem hxS,diskChains.mono _ inter_subset_right hdx⟩
  have he := prism_identity R x
  rw [push_fixed _ start hxS] at he
  refine ⟨-prism R (n+1) x,neg_mem (prism_mem _ stays hxS),?_⟩
  have he' : x - boundary (n+1) (-prism R (n+1) x) =
      push (atTime R 1) (n+1) x - prism R n (boundary n x) := by
    rw [map_neg,eq_sub_iff_add_eq.mpr he]
    abel
  change x - boundary (n+1) (-prism R (n+1) x) ∈ _
  rw [he']
  exact sub_mem (push_mem _ ends hxS) (prism_mem _ staysG hd)

end GraphRetract

theorem GraphRetract.kills {H G : Set Space} (D : GraphRetract H G 0) (n : ℕ) (a : ℝ) :
    diskChains.Kills n (upper a ∩ H) (upper a ∩ G) (upper a ∩ H) (upper a ∩ G) := by
  simpa only [add_zero] using D.kills_loss n a

end
end WildKnot.Cut
