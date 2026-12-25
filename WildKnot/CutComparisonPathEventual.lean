module

public import WildKnot.CutComparisonPathAdaptive

@[expose] public section

/-!
# Eventual smallness inside a subspace

A finite chain supported in a set U becomes subordinate to any cover by
relative neighborhoods in U. Neither the cover nor the ambient space
needs to be compact.
-/

namespace WildKnot.Energy.Adaptive
noncomputable section
open Set Filter Topology
open WildKnot.Singular
open WildKnot.Singular.PathModel

variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) (r : ℕ) {n : ℕ}
  (U : Set X) (J : Type) (V : J → Set X) (h : ∀ x ∈ U, ∃ i, V i ∈ 𝓝[U] x)

include h

theorem relative (φ : S X (n+1)) (hφ : range φ ⊆ U) :
    ∀ᶠ k : ℕ in atTop, ∀ q : Param (n+1) (n+1),
      (∀ u v : Δ (n+1), dist (affine q u) (affine q v) ≤ ratio n ^ k) →
        ∃ i, range (φ.comp (affine q)) ⊆ V i := by
  let : CompactSpace (Δ (n+1)) := isCompact_iff_compactSpace.mp (slice_compact _)
  have hn (u : Δ (n+1)) : ∃ i, u ∈ interior (φ ⁻¹' V i) := by
    obtain ⟨i,hi⟩ := h _ (hφ ⟨u,rfl⟩)
    refine ⟨i,mem_interior_iff_mem_nhds.mpr ?_⟩
    obtain ⟨W,hw,hW⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hi
    exact mem_of_superset (φ.continuous.continuousAt hw)
      fun v hv => hW ⟨hv,hφ ⟨v,rfl⟩⟩
  have hc : univ ⊆ ⋃ i, interior (φ ⁻¹' V i) := fun u _ => mem_iUnion.mpr (hn u)
  obtain ⟨δ,hd,hl⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun _ => isOpen_interior) hc
  filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n)
    (ratio_lt n)).eventually (gt_mem_nhds hd)] with k hk
  intro q hq
  obtain ⟨i,hi⟩ := hl (affine q (vertex n)) (mem_univ _)
  refine ⟨i,?_⟩
  rintro _ ⟨u,rfl⟩
  change affine q u ∈ φ ⁻¹' V i
  exact interior_subset (hi ((hq u _).trans_lt hk))

theorem relative_chain (x : Pullback.T X n) (hx : ∀ e, x e ≠ 0 → range e ⊆ U) :
    ∀ᶠ k : ℕ in atTop, ∀ e, ((Pullback.sd p PathBar.angleRoutes (character r) n)^[k] x) e ≠ 0 →
      ∃ i, range e ⊆ V i := by
  have hs : ∀ᶠ k : ℕ in atTop, ∀ w ∈ x.support, ∀ q : Param (n+1) (n+1),
      (∀ u v : Δ (n+1), dist (affine q u) (affine q v) ≤ ratio n ^ k) →
        ∃ i, range (w.comp (affine q)) ⊆ V i :=
    (eventually_all_finset _).mpr fun w hw =>
      relative U J V h w (hx _ (Finsupp.mem_support_iff.mp hw))
  filter_upwards [hs] with k hk
  intro z hz
  obtain ⟨w,hw,q,he,hq⟩ := Pullback.spread p PathBar.angleRoutes (character r)
    x k (Finsupp.mem_support_iff.mpr hz)
  rw [he]
  apply hk w hw q
  intro u v
  change dist (q.val u.val) (q.val v.val) ≤ _
  simpa using (hq _ _ _ (Couple.base u.property v.property)).dist_le

omit h in
theorem relabel {α β : Type} (e : α ≃ β) (x : α →₀ Coeff) (i : α) :
    (Finsupp.domLCongr (R := Coeff) e x) (e i) = x i := by
  change Finsupp.equivMapDomain e x (e i) = _
  rw [Finsupp.equivMapDomain_apply,Equiv.symm_apply_apply]

theorem eventually₁ (x : PathBar.Arrow X →₀ Coeff) (hx : ∀ e, x e ≠ 0 → range e.p ⊆ U) :
    ∀ᶠ k : ℕ in atTop, ∀ e, ((sd₁ p r)^[k] x) e ≠ 0 → ∃ i, range e.p ⊆ V i := by
  obtain ⟨y,rfl⟩ := Pullback.arrows.surjective x
  have hy (e) (he : y e ≠ 0) : range e ⊆ U := by
    rw [← edge_range]
    exact hx (edge e) (by rwa [Pullback.arrows,relabel])
  filter_upwards [relative_chain p r U J V h y hy] with k hk
  have he := (show Function.Semiconj (Pullback.arrows (Y := X))
      (Pullback.sd p PathBar.angleRoutes (character r) 1) (sd₁ p r)
      from fun z => (sd₁_apply p r z).symm).iterate_right k y
  rw [← he]
  intro e
  obtain ⟨φ,rfl⟩ := edge.surjective e
  rw [Pullback.arrows,relabel,edge_range]
  exact hk φ

theorem eventually₂ (x : C(PathBar.Δ,X) →₀ Coeff) (hx : ∀ e, x e ≠ 0 → range e ⊆ U) :
    ∀ᶠ k : ℕ in atTop, ∀ e, ((sd₂ p r)^[k] x) e ≠ 0 → ∃ i, range e ⊆ V i := by
  obtain ⟨y,rfl⟩ := Pullback.triangles.surjective x
  have hy (e) (he : y e ≠ 0) : range e ⊆ U := by
    rw [← simplex_range]
    exact hx (simplex e) (by rwa [Pullback.triangles,relabel])
  filter_upwards [relative_chain p r U J V h y hy] with k hk
  have he := (show Function.Semiconj (Pullback.triangles (Y := X))
      (Pullback.sd p PathBar.angleRoutes (character r) 2) (sd₂ p r)
      from fun z => (sd₂_apply p r z).symm).iterate_right k y
  rw [← he]
  intro e
  obtain ⟨φ,rfl⟩ := simplex.surjective e
  rw [Pullback.triangles,relabel,simplex_range]
  exact hk φ

end
end WildKnot.Energy.Adaptive
