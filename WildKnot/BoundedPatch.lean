module

public import WildKnot.LocalCut
public import WildKnot.BoundedTest
public import WildKnot.AngularAxis

@[expose] public section

/-!
# Patches with bounded exterior readings

A local uniform loss bound and matching of each finite set of columns give
a chart along any path of embeddings in the patch.
-/

namespace WildKnot

open Module Filter Topology Set unitInterval TauCeti Chains

noncomputable section

/-- All data at an individual knot in the common neighborhood. -/
structure BoundedSlice {m e : ℕ} (r : ℕ) (loss : ℝ)
    (j : Vec m →ₗ[Coeff] Vec e) (A : MV.Chain) where
  region : LocalCut r m
  test : BoundedTest region.projection loss
  attach : Attachment region A j

/-- The geometric compatibility needed locally on the space of embeddings.

In the 'matching' field the nearby triangulation need only recognize the
finitely many named columns of one triangulation. It may be chosen anew
each time, provided its projection in the common coordinates agrees.
-/
structure BoundedPatch (A : Curves → MV.Chain) (K : Curves) (r : ℕ) where
  domain : Set Curves
  near : domain ∈ 𝓝 K
  m : ℕ
  e : ℕ
  loss : ℝ
  j : Vec m →ₗ[Coeff] Vec e
  slice : ∀ L : Curves, L ∈ domain → IsEmbedding L → BoundedSlice r loss j (A L)
  matching : ∀ (L : Curves) hL emb v
      (S : Set (slice L hL emb).test.D.upper), S.Finite →
    ∀ᶠ L' in 𝓝 L, ∀ hL' emb',
      ∃ R : BoundedSlice r loss j (A L'),
        R.region.projection = (slice L' hL' emb').region.projection ∧
        Nonempty (BoundedTest.Match (slice L hL emb).test R.test v S)

namespace BoundedPatch

variable {A : Curves → MV.Chain} {K : Curves} {r : ℕ} (P : BoundedPatch A K r)

include P in
theorem finite (hK : IsEmbedding K) : Module.Finite Coeff (A K).H₁ :=
  (P.slice K (mem_of_mem_nhds P.near) hK).attach.finite

/- This is where a neighborhood in the space of curves becomes a connected
patch of time. -/
include P in
theorem along (f : C(I,Curves)) (he : ∀ t, IsEmbedding (f t)) (t : I) (eq : f t = K) :
    Nonempty (BoundedModel (fun u => finrank Coeff (A (f u)).H₁) t) := by
  subst K
  have hp := (f.continuous.tendsto t).eventually (show ∀ᶠ x in 𝓝 (f t), x ∈ P.domain from P.near)
  obtain ⟨a,b,_,hnear,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hp
  let B := Icc a b
  let g : C(B,Curves) := ⟨fun x => f x.val, f.continuous.comp continuous_subtypeVal⟩
  let L (y : B) := P.slice (g y) (hsub y.property) (he _)
  refine ⟨⟨B,hnear,isPreconnected_Icc,P.m,P.e,P.j,fun y => (L y).region.projection,
    fun y => (L y).attach.coordinates,P.loss,fun y => (L y).test,?_⟩⟩
  intro y v c hc d hd
  let S := Function.support (collect (L y).test.D.w c)
  have h := P.matching (g y) (hsub y.property) (he _) v S hc
  filter_upwards [(g.continuous.tendsto y).eventually h] with u hu
  obtain ⟨R,hp,⟨M⟩⟩ := hu (hsub u.property) (he _)
  obtain ⟨b,hb,hb'⟩ := M.transfer c Subset.rfl d hd
  change ∃ (T : BoundedTest (L u).region.projection P.loss) (z : Expanded T.D.w),
    T.readout z = (L y).test.readout c ∧
      T.z v - T.D.boundary z ∈ filtration T.D.v d
  have e : R.region.projection = (L u).region.projection := hp
  rw [← e]
  exact ⟨R.test,b,hb,hb'⟩

end BoundedPatch
end
end WildKnot
