import Quadrisecants.Rays
import Quadrisecants.Prescription
import Quadrisecants.Regrade

/-!
# Repeated rays near a nonflat point

Failure of local flatness forces repeated directions on every short arc.
Counting points occurring in repeated rays avoids any genericity assumption.
With finite incidence on individual rays this also counts directions.
-/

namespace Quadrisecants.Repeated

open Set Metric Filter
open scoped Topology
open Quadrisecants.Wild Quadrisecants.Columns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]

theorem flat_ordered {B : ℝ} {γ : ℝ → E} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) (ha : Prescription.RadialOrder γ B) :
    FlatAt (γ '' Icc (-B) B) 0 := by
  obtain ⟨s,_,hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show -B ≤ B by linarith)) hc.norm
  let R := max B ‖γ s‖ + 1
  have hBR : B < R := (le_max_left _ _).trans_lt (lt_add_one _)
  have hR := hB.trans hBR
  have hn (t : ℝ) (ht : t ∈ Icc (-B) B) : ‖γ t‖ < R :=
    ((hmax ht).trans (le_max_right B _)).trans_lt (lt_add_one _)
  obtain ⟨H,_,hend,hset⟩ :=
    Prescription.prescribe_ordered hB hBR hc hi h0 hn ha
  obtain ⟨e,hs,_,hz,he⟩ := Regrade.of_fixed_faces hR H
    (fun p h => hend p (.inl h)) (fun p h => hend p (.inr h))
  have hmaps : MapsTo γ (Icc (-B) B) e.source := by
    rw [hs]
    exact fun t ht => mem_ball_zero_iff.mpr (hn t ht)
  refine Rays.of_new_radius hB hc hi e hmaps (hs.symm ▸ mem_ball_self hR) hz ?_
  intro t ht
  by_cases hx : t = 0
  · simp [hx,h0,hz]
  have hγ : γ t ≠ 0 := by
    rw [← h0]
    exact hi.ne ht ⟨neg_nonpos.mpr hB.le,hB.le⟩ hx
  let p : Prescription.Cylinder E R :=
    (⟨‖γ t‖⁻¹ • γ t, Polar.direction_mem hγ⟩, ⟨‖γ t‖,norm_nonneg _,(hn t ht).le⟩)
  have hp : (p.2:ℝ) • (p.1:E) = γ t := (direction_spec (norm_pos_iff.mpr hγ)).2
  have he' : e ((p.2:ℝ) • (p.1:E)) = ((H p).2:ℝ) • ((H p).1:E) := he p
  rw [hp] at he'
  rw [he',Diameter.size (H p).2.property.1 (mem_sphere_zero_iff_norm.mp (H p).1.property)]
  exact hset p t ht hp

theorem flat_origin {B : ℝ} {γ : ℝ → E} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) (ha : InjOn (fun t => ‖γ t‖⁻¹ • γ t) (Icc (-B) B \ {0})) :
    FlatAt (γ '' Icc (-B) B) 0 := by
  exact flat_ordered hB hc hi h0 (Prescription.of_angular_inj h0 ha)

theorem flat_of_injOn {B : ℝ} {γ : ℝ → E} (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (ha : InjOn (Angular.angular γ (γ 0)) (Icc (-B) B \ {0})) :
    FlatAt (γ '' Icc (-B) B) (γ 0) := by
  apply Rays.flat_at_sub
  rw [image_image]
  apply flat_origin (γ := fun t => γ t - γ 0) hB (hc.sub continuousOn_const) _
    (sub_self _) ha
  exact fun _ h₁ _ h₂ he => hi h₁ h₂ (sub_left_inj.mp he)

/-- Noncentral points that share a ray from p with another noncentral point. -/
def hits (K : Set E) (p : E) : Set E :=
  {x ∈ K | x ≠ p ∧ ∃ y ∈ K, y ≠ p ∧ y ≠ x ∧ direction (y - p) = direction (x - p)}

noncomputable def directions (K : Set E) (p : E) : Set E :=
  (fun x => direction (x - p)) '' hits K p

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℝ S] {k : S → E}
  {p : E} {U : Set E}

theorem infinite_hits (hk : Topology.IsEmbedding k)
    (hp : p ∈ wildSet (range k)) (hU : U ∈ 𝓝 p) :
    (hits (range k ∩ U) p).Infinite := by
  obtain ⟨⟨s,rfl⟩,hw⟩ := hp
  intro hf
  have hv : (hits (range k ∩ U) (k s))ᶜ ∈ 𝓝 (k s) :=
    hf.isClosed.isOpen_compl.mem_nhds (fun h => h.2.1 rfl)
  obtain ⟨γ,B,hB,hc,hi,he,hs,hg⟩ := shrink_arc hk s (inter_mem hU hv)
  apply hw
  apply (flatAt_congr hg).mp
  rw [← he]
  apply flat_of_injOn hB hc hi
  intro x hx y hy hxy
  by_contra hne
  have h0 : 0 ∈ Icc (-B) B := ⟨neg_nonpos.mpr hB.le,hB.le⟩
  have h₁ := hs (mem_image_of_mem γ hx.1)
  have h₂ := hs (mem_image_of_mem γ hy.1)
  have hnx : γ x ≠ k s := (hi.ne hx.1 h0 hx.2).trans_eq he
  have hny : γ y ≠ k s := (hi.ne hy.1 h0 hy.2).trans_eq he
  apply h₂.2.2
  refine ⟨⟨h₂.1,h₂.2.1⟩,hny,γ x,⟨h₁.1,h₁.2.1⟩,hnx,hi.ne hx.1 hy.1 hne,?_⟩
  rw [← he]
  exact hxy

theorem infinite_directions (hk : Topology.IsEmbedding k)
    (hp : p ∈ wildSet (range k)) (hU : U ∈ 𝓝 p)
    (hf : ∀ v : E, {x ∈ range k ∩ U | direction (x - p) = v}.Finite) :
    (directions (range k ∩ U) p).Infinite := by
  intro he
  apply infinite_hits hk hp hU
  apply (he.biUnion (fun v _ => hf v)).subset
  intro x hx
  exact mem_biUnion (mem_image_of_mem _ hx) ⟨hx.1,rfl⟩

end Quadrisecants.Repeated

