import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Gluing a compact graph to the identity

Each projection of the graph parametrizes the same compact set. On
its frontier the graph is diagonal, so the two directions extend by
the identity. Compactness controls pairs with at least one endpoint
in the set, which gives uniform continuity in both directions.
-/

namespace Quadrisecants.Glue

open Set

/-- A continuous self-map equal to the identity outside a compact set
is uniformly continuous. The other endpoint of a close pair need not
belong to the compact set. -/
theorem uniformContinuous_of_fixed_compl {X : Type*} [UniformSpace X]
    {K : Set X} {f : X → X} (hk : IsCompact K) (hc : Continuous f)
    (hf : ∀ x ∈ Kᶜ, f x = x) : UniformContinuous f := by
  apply uniformContinuous_def.mpr
  intro r hr
  have hu := hk.uniformContinuousAt_of_continuousAt f (fun _ _ => hc.continuousAt)
    (symmetrize_mem_uniformity hr)
  apply Filter.mem_of_superset (Filter.inter_mem (symmetrize_mem_uniformity hu) hr)
  rintro ⟨x,y⟩ ⟨hxy, h⟩
  change (f x, f y) ∈ r
  by_cases hx : x ∈ K
  · exact (hxy.1 hx).1
  by_cases hy : y ∈ K
  · exact (hxy.2 hy).2
  rw [hf x hx, hf y hy]
  exact h

section Extension

variable {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X}
  {G : Set (X × X)}

/-- The projection `a` identifies the graph with `K`. Read the other
coordinate through its continuous inverse, then paste on the closed
complement of the interior. -/
private theorem extend_projection (hg : IsCompact G) (a b : X × X → X)
    (ca : Continuous a) (cb : Continuous b) (ha : a '' G = K) (ia : InjOn a G)
    (hb : ∀ x ∈ frontier K, ∃ p ∈ G, a p = x ∧ b p = x) :
    ∃ f : X → X, Continuous f ∧ (∀ p ∈ G, f (a p) = b p) ∧ (∀ x ∈ Kᶜ, f x = x) := by
  classical
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp hg
  have hk : IsClosed K := (ha ▸ hg.image ca : IsCompact K).isClosed
  have he := ca.continuousOn.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (ia x.2 y.2 h))
  let e : G ≃ₜ K := he.toIsEmbedding.toHomeomorph.trans
    (.setCongr ((range_domRestrict a G).trans ha))
  let g : K → X := fun x => b (e.symm x).val
  have cg : Continuous g := cb.comp (continuous_subtype_val.comp e.symm.continuous)
  let f : X → X := fun x => if hx : x ∈ K then g ⟨x,hx⟩ else x
  have hin (x : K) : f x = g x := by simp [f, x.property]
  have hout (x : X) (hx : x ∈ Kᶜ) : f x = x := by
    exact dite_eq_right (show x ∉ K from hx)
  have hgraph (p : X × X) (hp : p ∈ G) : f (a p) = b p := by
    let q : G := ⟨p,hp⟩
    change f (e q).val = b q.val
    rw [hin, show g (e q) = b q.val by unfold g; rw [e.symm_apply_apply]]
  refine ⟨f, ?_, hgraph, hout⟩
  have ci : ContinuousOn f K := by
    rw [continuousOn_iff_continuous_domRestrict, show K.domRestrict f = g from funext hin]
    exact cg
  have co : ContinuousOn f (interior K)ᶜ := by
    apply continuousOn_id.congr
    intro x hx
    by_cases h : x ∈ K
    · have hfr : x ∈ frontier K := ⟨subset_closure h, hx⟩
      obtain ⟨p, hp, h₁, h₂⟩ := hb x hfr
      exact (congrArg f h₁.symm).trans ((hgraph p hp).trans h₂)
    exact hout x h
  apply continuousOn_univ.mp
  apply (ci.union_of_isClosed co hk isOpen_interior.isClosed_compl).mono
  intro x _
  exact (em (x ∈ interior K)).imp_left (fun h => interior_subset h)

omit [TopologicalSpace X] [T2Space X] in
private theorem inverse_on_union {a b : X × X → X} (ha : a '' G = K)
    {f g : X → X} (hf : ∀ p ∈ G, f (a p) = b p) (hg : ∀ p ∈ G, g (b p) = a p)
    (hf' : ∀ x ∈ Kᶜ, f x = x) (hg' : ∀ x ∈ Kᶜ, g x = x) :
    Function.LeftInverse g f := by
  intro x
  by_cases hx : x ∈ K
  · obtain ⟨p, hp, rfl⟩ := ha.symm.subset hx
    rw [hf p hp, hg p hp]
  rw [hf' x hx, hg' x hx]

/-- The two coordinate constructions are mutual inverses, including
when the graph is empty. -/
theorem glue_graph (hg : IsCompact G) (h₁ : Prod.fst '' G = K)
    (h₂ : Prod.snd '' G = K) (i₁ : InjOn Prod.fst G) (i₂ : InjOn Prod.snd G)
    (hb : ∀ x ∈ frontier K, (x,x) ∈ G) :
    ∃ e : X ≃ₜ X, (∀ p ∈ G, e p.1 = p.2) ∧ (∀ x ∈ Kᶜ, e x = x) := by
  obtain ⟨f, cf, hf, hf'⟩ :=
    extend_projection hg Prod.fst Prod.snd continuous_fst continuous_snd h₁ i₁
      (fun x hx => ⟨(x,x), hb x hx, rfl, rfl⟩)
  obtain ⟨g, cg, hg, hg'⟩ :=
    extend_projection hg Prod.snd Prod.fst continuous_snd continuous_fst h₂ i₂
      (fun x hx => ⟨(x,x), hb x hx, rfl, rfl⟩)
  let e : X ≃ₜ X := {
    toFun := f
    invFun := g
    left_inv := inverse_on_union h₁ hf hg hf' hg'
    right_inv := inverse_on_union h₂ hg hf hg' hf'
    continuous_toFun := cf
    continuous_invFun := cg }
  exact ⟨e, hf, hf'⟩

end Extension

/-- The inverse of the glued homeomorphism is uniformly continuous
on the entire metric space. -/
theorem of_compact_graph {X : Type*} [MetricSpace X] {G : Set (X × X)} {K : Set X}
    (hg : IsCompact G) (h₁ : Prod.fst '' G = K) (h₂ : Prod.snd '' G = K)
    (i₁ : InjOn Prod.fst G) (i₂ : InjOn Prod.snd G)
    (hb : ∀ x ∈ frontier K, (x,x) ∈ G) :
    ∃ e : X ≃ₜ X, (∀ p ∈ G, e p.1 = p.2) ∧ (∀ x ∈ Kᶜ, e x = x) ∧
      UniformContinuous e.symm := by
  obtain ⟨e, he, he'⟩ := glue_graph hg h₁ h₂ i₁ i₂ hb
  have hk : IsCompact K := h₁ ▸ hg.image continuous_fst
  refine ⟨e, he, he', uniformContinuous_of_fixed_compl hk e.symm.continuous ?_⟩
  intro x hx
  exact e.injective ((e.apply_symm_apply x).trans (he' x hx).symm)

end Quadrisecants.Glue
