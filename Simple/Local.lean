module

public import Simple.Motion
public import Simple.Spatial
public import Simple.Retraction
public import Simple.Compare

@[expose] public section

/-!
# The two endpoint inclusions of a short isotopy

In a five-dimensional Euclidean space, thicken the pullback of the angular
cover by two different radii. The displacement field is only prescribed
on the track. The two radii absorb its angular error, so the dual motion
argument applies to ordinary relative cycles. Pulling the filling back costs
at most η in height. For sufficiently short intervals this is within the
allowance of the completed relative chain comparison.
-/

namespace WildKnot.Track
open Set Filter Topology unitInterval Singular
noncomputable section

theorem short_equivalence {K : Curves} {q : AngularAxis} {r : ℕ}
    (he : IsEmbedding K) (hq : AngularAxis.valid K q) (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : C(I,Curves), (∀ t, IsEmbedding (f t)) →
      (∀ t, dist (f t) K < δ) →
      Nonempty ((Energy.system (f 0) q r).H₁ ≃ₗ[Coeff] (Energy.system (f 1) q r).H₁) := by
  let η := 1 / (32 * (r : ℝ))
  have hp : 0 < η := by unfold η; positivity
  have hs : η < 1/4 := by
    have h : (1:ℝ) ≤ r := by exact_mod_cast hr
    unfold η
    rw [div_lt_div_iff₀] <;> linarith
  have cost : (r:ℝ) * η ≤ 3/32 := by
    unfold η
    field_simp
    norm_num
  obtain ⟨δ,hd,h⟩ := spatial q K he hq (η/2) (half_pos hp)
  refine ⟨δ,hd,fun f hf close => ?_⟩
  obtain ⟨_,M,h0,hM,hb,ha⟩ := h f hf close
  apply compare f q hp hs hr cost
  intro e n _ b x hx dx
  apply pull_fill f q e hp hs hx dx
  have inj : region f q (b+η) (η/2) ⊆ region f q (b+η) η :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans (half_lt_self hp)⟩
  have sub : cap f q e (b+η) (η/2) ⊆ cap f q e (b+η) η :=
    fun _ h => ⟨inj h.1,h.2⟩
  have init (p : E) : motion M e (0,p) = p := by
    have ht : advance e 0 p.2.1 = p.2.1 := by simp [advance]
    change (p.1,advance e 0 p.2.1,(M ((clip p.2.1,clip (advance e 0 p.2.1)),point p.2)).2,
      (M ((clip p.2.1,clip (advance e 0 p.2.1)),point p.2)).1) = p
    rw [ht,h0]
    rfl
  refine relative_of_motion (region_open f q _ _) (cap_open f q e _ _)
    (fun _ h => h.1) inj sub (by norm_num : (0:ℝ) < 5) (motion M e) init
    (fun _ ht _ hy h => hy (backward hM ha e ht h))
    (fun _ ht _ hy h => hy ⟨backward hM ha e ht h.1, advance_collar e ht h.2⟩)
    (fun _ hy h => hy ⟨backward hM ha e (by simp) h,escape e h.2.1⟩)
    (fun _ ht y _ _ => shift_bound hb e ht y) n
    (onSet_mono (Pull.lifted_region (half_pos hp)) hx) (onSet_mono ?_ dx)
  rintro p ⟨ha',hm,he'⟩
  refine ⟨Pull.lifted_region (half_pos hp) ⟨ha',hm⟩,?_⟩
  rw [he']
  cases e <;> norm_num [collar,endpoint]

/-- The comparison is an isomorphism, with no finite generation hypothesis. -/
theorem local_equivalence (f : C(I,Curves)) (he : ∀ s, IsEmbedding (f s)) (t : I)
    (q : AngularAxis) (hq : AngularAxis.valid (f t) q) (r : ℕ) (hr : 0 < r) :
    ∀ᶠ s in 𝓝 t, Nonempty ((Energy.system (f s) q r).H₁ ≃ₗ[Coeff]
      (Energy.system (f t) q r).H₁) := by
  obtain ⟨δ,hd,h⟩ := short_equivalence (he t) hq hr
  have near : ∀ᶠ s in 𝓝 t, dist (f s) (f t) < δ :=
    f.continuous.continuousAt (Metric.ball_mem_nhds _ hd)
  obtain ⟨l,u,ht,hu,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds near
  filter_upwards [hu] with s hs
  let g : C(I,Curves) := ⟨fun x => f (Icc.convexComb s t x),
    f.continuous.comp (Icc.continuous_convexComb s t)⟩
  have hw (x : I) : Icc.convexComb s t x ∈ Icc l u := by
    rcases le_total s t with hy|hy
    · exact ⟨hs.1.trans (Icc.le_convexComb hy x), (Icc.convexComb_le hy x).trans ht.2⟩
    rw [← Icc.convexComb_symm]
    exact ⟨ht.1.trans (Icc.le_convexComb hy _), (Icc.convexComb_le hy _).trans hs.2⟩
  have hh := h g (fun _ => he _) (fun x => hsub (hw x))
  rw [show g 0 = f s from congrArg f (Icc.convexComb_zero _ _),
    show g 1 = f t from congrArg f (Icc.convexComb_one _ _)] at hh
  exact hh

end
end WildKnot.Track
