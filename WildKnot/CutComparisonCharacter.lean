module

public import WildKnot.CutComparisonProjection
public import WildKnot.SingularSmall

@[expose] public section

/-!
# Simultaneous control of height, character and an open cover

Take all simplices of width at most η whose auxiliary angle images have
diameter less than one third of a turn. The latter condition guarantees
coherent integer transport even if different faces of a singular simplex
are identified. Every filling can be subdivided to meet both conditions.
-/

open Set

namespace WildKnot.Cut.Orbit
open Standard Singular
noncomputable section

variable {η : ℝ} {n m : ℕ} {L : Lift η}

def Clean (L : Lift η) (n : ℕ) : Submodule ℚ (Chain E n) where
  carrier := {x | clean L x}
  zero_mem' := by simp [clean]
  add_mem' := by
    classical
    intro x y hx hy σ h
    exact (Finset.mem_union.mp (Finsupp.support_add h)).elim (hx σ) (hy σ)
  smul_mem' := fun _ _ hx σ h => hx σ (Finsupp.support_smul h)

theorem clean_map (F : Chain E n →ₗ[ℚ] Chain E m)
    (hs : ∀ (A : Set E) (x : Chain E n), x ∈ onSet n A → F x ∈ onSet m A)
    {x : Chain E n} (hx : clean L x) : clean L (F x) := by
  change F x ∈ Clean L m
  rw [sum_gens x,map_sum]
  apply Submodule.sum_mem
  intro σ hσ
  rw [map_smul]
  apply Submodule.smul_mem
  let A := σ.val '' slice n
  have hc : (gen σ) ∈ onSet n A := gen_mem (fun u hu => ⟨u,hu,rfl⟩)
  intro τ hτ
  have ht : τ.Within A := hs _ _ hc τ hτ
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨v,hv,he⟩ := ht u hu
    rw [← he]
    exact (hx σ hσ).inside v hv
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := ht u hu
    obtain ⟨q,hq,he'⟩ := ht v hv
    rw [← he,← he']
    exact (hx σ hσ).width _ hp _ hq
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := ht u hu
    obtain ⟨q,hq,he'⟩ := ht v hv
    rw [← he,← he']
    exact (hx σ hσ).small _ hp _ hq
  · obtain ⟨i,hi⟩ := (hx σ hσ).fine
    refine ⟨i,fun u hu => ?_⟩
    obtain ⟨v,hv,he⟩ := ht u hu
    rw [← he]
    exact hi _ hv
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := ht u hu
    obtain ⟨q,hq,he'⟩ := ht v hv
    rw [← he,← he']
    exact (hx σ hσ).other _ hp _ hq

/-- Open sets on which both angular widths are small. -/
def patch (L : Lift η) (i : ℝ × Angle) : Set Space :=
  ((Set.range L.line.curve)ᶜ ∩
      (L.phase ∘ diskIncl) ⁻¹' Metric.ball i.2 (1/6)) ∩
    Prod.fst ⁻¹' Metric.ball i.1 (η/2)

theorem patch_open (i : ℝ × Angle) : IsOpen (patch L i) :=
  (L.continuous.isOpen_inter_preimage L.line.closed.isClosed_range.isOpen_compl
    Metric.isOpen_ball).inter (Metric.isOpen_ball.preimage continuous_fst)

/-- Refine by the specified open cover at the same time. -/
def smallPatch (L : Lift η) (i : (ℝ × Angle) × Bool) : Set Space :=
  patch L i.1 ∩ L.cover.lift i.2

theorem smallPatch_open (i : (ℝ × Angle) × Bool) : IsOpen (smallPatch L i) :=
  (patch_open _).inter (L.cover.lift_open _)

def dualPatch (L : Lift η) (i : ((ℝ × Angle) × Bool) × Angle) : Set Space :=
  smallPatch L i.1 ∩ ((Set.range L.line.curve)ᶜ ∩
    (L.aux.phase ∘ diskIncl) ⁻¹' Metric.ball i.2 (1/6))

theorem dualPatch_open (i : ((ℝ × Angle) × Bool) × Angle) : IsOpen (dualPatch L i) :=
  (smallPatch_open _).inter
    (L.aux.continuous.isOpen_inter_preimage L.line.closed.isClosed_range.isOpen_compl
      Metric.isOpen_ball)

theorem good_patch {i : ℝ × Angle} {j : Bool} {k : Angle} {σ : Simplex E n}
    (hd : σ.Within (diskIncl '' dualPatch L ((i,j),k))) : Good L σ := by
  have hh : σ.Within (diskIncl '' smallPatch L (i,j)) := by
    intro u hu
    obtain ⟨p,hp,he⟩ := hd u hu
    exact ⟨p,hp.1,he⟩
  have h : σ.Within (diskIncl '' patch L i) := by
    intro u hu
    obtain ⟨p,hp,he⟩ := hh u hu
    exact ⟨p,hp.1,he⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro u hu
    obtain ⟨p,hp,he⟩ := h u hu
    exact ⟨p,hp.1.1,he⟩
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := h u hu
    obtain ⟨q,hq,he'⟩ := h v hv
    rw [← he,← he']
    have h₁ : dist p.1 i.1 < η/2 := hp.2
    have h₂ : dist q.1 i.1 < η/2 := hq.2
    change p.1 - q.1 ≤ η
    rw [Real.dist_eq] at h₁ h₂
    linarith [(abs_lt.mp h₁).2,(abs_lt.mp h₂).1]
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := h u hu
    obtain ⟨q,hq,he'⟩ := h v hv
    rw [← he,← he']
    have h₁ : dist (L.phase (diskIncl p)) i.2 < 1/6 := hp.1.2
    have h₂ : dist (L.phase (diskIncl q)) i.2 < 1/6 := hq.1.2
    exact lt_of_le_of_lt (dist_triangle_right _ _ i.2) (by linarith)
  · refine ⟨j,fun u hu => ?_⟩
    obtain ⟨p,hp,he⟩ := hh u hu
    exact ⟨p,hp.2,he⟩
  · intro u hu v hv
    obtain ⟨p,hp,he⟩ := hd u hu
    obtain ⟨q,hq,he'⟩ := hd v hv
    rw [← he,← he']
    have h₁ : dist (L.aux.phase (diskIncl p)) k < 1/6 := hp.2.2
    have h₂ : dist (L.aux.phase (diskIncl q)) k < 1/6 := hq.2.2
    exact lt_of_le_of_lt (dist_triangle_right _ _ k) (by linarith)

theorem subdivide_clean {a : ℝ} {x : Chain E (n+1)}
    (hx : x ∈ diskChains.onSet (n+1) (L.line.complement a)) :
    ∃ k : ℕ, clean L ((subdivide (n+1))^[k] x) := by
  have hsub : L.line.complement a ⊆ ⋃ i, dualPatch L i := by
    intro p hp
    obtain ⟨j,hj⟩ := L.cover.cover (down p)
    exact mem_iUnion.mpr ⟨(((p.1,L.phase (diskIncl p)),j),L.aux.phase (diskIncl p)),⟨⟨⟨hp.2,Metric.mem_ball_self
      (by norm_num : (0:ℝ) < 1/6)⟩,Metric.mem_ball_self (half_pos L.line.positive)⟩,hj⟩,hp.2,
      Metric.mem_ball_self (by norm_num : (0:ℝ) < 1/6)⟩
  obtain ⟨k,hk⟩ := (eventually_small diskIncl_embedding (dualPatch L) dualPatch_open x
    (diskChains.mono _ hsub hx)).exists
  refine ⟨k,fun σ hσ => ?_⟩
  obtain ⟨⟨⟨i,j⟩,d⟩,hi⟩ := hk σ hσ
  exact good_patch hi

/-- Correct on the prescribed boundary during subdivision. -/
theorem clean_relative {A T : Set Space} (k : ℕ) (x : Chain E (n+1)) (y : Chain E (n+2))
    (hx : x ∈ diskChains.onSet (n+1) A) (hf : clean L x)
    (hy : y ∈ diskChains.onSet (n+2) A)
    (hz : x - boundary (n+1) y ∈ diskChains.onSet (n+1) T)
    (hk : clean L ((subdivide (n+2))^[k] y)) :
    ∃ z : Chain E (n+2), z ∈ diskChains.onSet (n+2) A ∧ clean L z ∧
      x - boundary (n+1) z ∈ diskChains.onSet (n+1) T := by
  induction k generalizing x y with
  | zero => exact ⟨y,hy,hk,hz⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hk
    have hs := diskSubdivision.preserves hz
    change subdivide (n+1) (x - boundary (n+1) y) ∈ diskChains.onSet (n+1) T at hs
    rw [map_sub,← boundary_subdivide] at hs
    obtain ⟨z,hz',hsmall,he⟩ := ih (subdivide _ x) (subdivide _ y)
      (diskSubdivision.preserves hx) (clean_map _ (fun _ _ h => op_mem (Affine.sd _) h) hf)
      (diskSubdivision.preserves hy) hs hk
    have hd : boundary n (x - boundary (n+1) y) ∈ diskChains.onSet n T :=
      diskChains.boundary _ _ _ hz
    rw [map_sub,Singular.square,sub_zero] at hd
    have hh : clean L (H (n+1) x) := clean_map _ (fun _ _ h => op_mem (Affine.hom _) h) hf
    refine ⟨H _ x + z, add_mem (diskSubdivision.support _ _ _ hx) hz',
      (Clean L _).add_mem hh hsmall, ?_⟩
    rw [map_add,eq_sub_of_add_eq (homotopy x),
      show x - (x - subdivide (n+1) x - H n (boundary n x) + boundary (n+1) z) =
        H n (boundary n x) + (subdivide (n+1) x - boundary (n+1) z) by abel]
    exact add_mem (diskSubdivision.support _ _ _ hd) he

theorem clean_fill (single : SingleLine L.line n) (b : ℝ)
    {x : Chain E (n+1)}
    (hx : x ∈ diskChains.onSet (n+1) (L.line.complement (b+2*η)))
    (hf : clean L x)
    (hz : boundary n x ∈ diskChains.onSet n (side rim (b+2*η))) :
    ∃ y ∈ diskChains.onSet (n+2) (L.line.complement b), clean L y ∧
      x - boundary (n+1) y ∈ diskChains.onSet (n+1) (side rim b) := by
  have h := L.line.relative_cut b diskSubdivision n inter_subset_left
    (side_mono rim (show b ≤ b+2*η by linarith [L.line.positive]))
    (upper_acyclic _ _) (upper_acyclic _ _) (single b)
  obtain ⟨y,hy,he⟩ := h x hx hz
  obtain ⟨k,hk⟩ := subdivide_clean hy
  have hsub : L.line.complement (b+2*η) ⊆ L.line.complement b :=
    fun _ h => ⟨(L.line.avoid b h.1).1,h.2⟩
  exact clean_relative k x y (diskChains.mono _ hsub hx) hf hy he hk

end
end WildKnot.Cut.Orbit
