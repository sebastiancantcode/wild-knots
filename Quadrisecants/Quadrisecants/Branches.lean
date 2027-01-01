import Quadrisecants.Scale
import Quadrisecants.Repeated

/-!
# Straightening when the radial order is consistent

On either branch, successive visits to a ray should occur in order
of increasing distance as one moves away from the centre. Between
branches allow arbitrary contacts, requiring only that the same
branch is always inner. No homeomorphism pairing whole tails is needed.
-/

namespace Quadrisecants.Branches

open Set Filter
open scoped Topology
open Quadrisecants.Wild Quadrisecants.Columns

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ : ℝ → E} {B : ℝ}

/-- An ordered pair is written with the inner point first. -/
def Inner (γ : ℝ → E) (s t : ℝ) : Prop :=
  0 < ‖γ s‖ ∧ ‖γ s‖ < ‖γ t‖ ∧ direction (γ s) = direction (γ t)

/-- A branch is traversed outwards when the absolute parameter increases. -/
def Outward (γ : ℝ → E) (B : ℝ) : Prop :=
  ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B, Inner γ s t →
    (0 < s → 0 < t → s < t) ∧ (s < 0 → t < 0 → t < s)

def BothOrders (γ : ℝ → E) (B : ℝ) : Prop :=
  (∃ s ∈ Icc (-B) B, ∃ t ∈ Icc (-B) B, Inner γ s t ∧ s < 0 ∧ 0 < t) ∧
  (∃ s ∈ Icc (-B) B, ∃ t ∈ Icc (-B) B, Inner γ s t ∧ 0 < s ∧ t < 0)

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- Reparameterization can be restricted to a symmetric interval in its
image. Compactness ensures that the germ has not changed. -/
theorem reparameterize (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) {θ : ℝ → ℝ} (ct : Continuous θ) (ht : θ 0 = 0)
    (mt : StrictMono θ)
    (hord : ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B, Inner γ s t → |θ s| < |θ t|) :
    FlatAt (γ '' Icc (-B) B) 0 := by
  let S := Icc (-B) B
  have z : 0 ∈ S := ⟨neg_nonpos.mpr hB.le,hB.le⟩
  have hθ : BijOn θ S (θ '' S) := ⟨mapsTo_image _ _,mt.injective.injOn,fun _ h => h⟩
  let f := Function.invFunOn θ S
  have hf : ContinuousOn f (θ '' S) :=
    Polar.continuousOn_inverse isCompact_Icc ct.continuousOn hθ
  have hneg : θ (-B) < 0 := ht ▸ mt (neg_lt_zero.mpr hB)
  have hpos : 0 < θ B := ht ▸ mt hB
  let c := min (-θ (-B)) (θ B)
  have cp : 0 < c := lt_min (neg_pos.mpr hneg) hpos
  let T := Icc (-c) c
  have sub : T ⊆ θ '' S := by
    intro u hu
    have h₁ : θ (-B) ≤ -c := by
      have : c ≤ -θ (-B) := min_le_left _ _
      linarith
    have h₂ : c ≤ θ B := min_le_right _ _
    exact ct.continuousOn.surjOn_Icc (s := S)
      (left_mem_Icc.mpr (z.1.trans z.2)) (right_mem_Icc.mpr (z.1.trans z.2))
      ⟨h₁.trans hu.1,hu.2.trans h₂⟩
  have ha : MapsTo f T S := fun _ hx => hθ.surjOn.mapsTo_invFunOn (sub hx)
  have h₁ : ∀ x ∈ S, f (θ x) = x := fun _ h => hθ.invOn_invFunOn.1 h
  have h₂ : ∀ y ∈ T, θ (f y) = y := fun _ h => hθ.invOn_invFunOn.2 (sub h)
  have hf0 : f 0 = 0 := by simpa only [ht] using h₁ 0 z
  have hif : InjOn f T := fun x hx y hy he =>
    (h₂ x hx).symm.trans ((congrArg θ he).trans (h₂ y hy))
  have small : FlatAt ((γ ∘ f) '' T) 0 := by
    refine Repeated.flat_ordered cp (hc.comp (hf.mono sub) ha)
      (hi.comp hif ha) (by simp [hf0,h0]) ?_
    intro s hs t ht' hps hlt he
    have h := hord _ (ha hs) _ (ha ht') ⟨hps,hlt,he⟩
    rwa [h₂ s hs,h₂ t ht'] at h
  refine (flatAt_congr (K := (γ ∘ f) '' T) (L := γ '' S) ?_).mp small
  let A := S ∩ (θ ⁻¹' Ioo (-c) c)ᶜ
  have ka : IsCompact A := isCompact_Icc.inter_right (isOpen_Ioo.preimage ct).isClosed_compl
  have hv : (γ '' A)ᶜ ∈ 𝓝 (0:E) := by
    apply (ka.image_of_continuousOn (hc.mono inter_subset_left)).isClosed.isOpen_compl.mem_nhds
    rintro ⟨x,hx,he⟩
    have ex : x = 0 := hi hx.1 z (he.trans h0.symm)
    apply hx.2
    rw [mem_preimage,ex,ht]
    exact ⟨neg_lt_zero.mpr cp,cp⟩
  filter_upwards [hv] with y hy
  constructor
  · rintro ⟨t,h,rfl⟩
    exact mem_image_of_mem γ (ha h)
  · rintro ⟨t,h,rfl⟩
    have hu : θ t ∈ Ioo (-c) c := by
      by_contra hh
      exact hy ⟨t,⟨h,hh⟩,rfl⟩
    exact ⟨θ t,Ioo_subset_Icc_self hu,congrArg γ (h₁ t h)⟩


/-- If the positive branch is the inner one on every shared ray, ordinary
outward order on each individual branch suffices for straightening. -/
theorem positive_inner (hB : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (h0 : γ 0 = 0) (hout : Outward γ B)
    (hcross : ∀ s ∈ Icc (-B) B, ∀ t ∈ Icc (-B) B, Inner γ s t → s < 0 → 0 < t → False) :
    FlatAt (γ '' Icc (-B) B) 0 := by
  obtain ⟨θ,ct,ht,mt,hθ⟩ := Scale.asymmetric hB hc hi h0
  refine reparameterize hB hc hi h0 ct ht mt ?_
  intro s hs t htm h
  have nz (x : ℝ) (h : 0 < ‖γ x‖) : x ≠ 0 := by
    rintro rfl
    simp [h0] at h
  obtain ⟨hp,hn⟩ := hout s hs t htm h
  have n (x : ℝ) (hx : x < 0) : θ x < 0 := ht ▸ mt hx
  have p (x : ℝ) (hx : 0 < x) : 0 < θ x := ht ▸ mt hx
  rcases (nz s h.1).lt_or_gt with hns|hps <;>
    rcases (nz t (h.1.trans h.2.1)).lt_or_gt with hnt|hpt
  · rw [abs_of_neg (n _ hns),abs_of_neg (n _ hnt)]
    exact neg_lt_neg (mt (hn hns hnt))
  · exact (hcross s hs t htm h hns hpt).elim
  · exact hθ s hs t htm hps hnt h.2.1.le
  · rw [abs_of_pos (p _ hps),abs_of_pos (p _ hpt)]
    exact mt (hp hps hpt)

/-- Extend the positive coordinate as the identity on negative arguments
and as a translation above the endpoint. -/
theorem extend_positive {B : ℝ} (hB : 0 < B) {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc 0 B)) (hm : StrictMonoOn f (Icc 0 B)) (hz : f 0 = 0) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ StrictMono θ ∧
      (∀ x ∈ Icc 0 B, θ x = f x) ∧ ∀ x ≤ 0, θ x = x := by
  let k := fun x : ℝ => max 0 (min x B)
  have ck : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have mk (x) : k x ∈ Icc 0 B := ⟨le_max_left _ _, max_le hB.le (min_le_right _ _)⟩
  let θ := fun x => min 0 x + f (k x) + max 0 (x-B)
  have ch : Continuous (fun x => f (k x)) := hc.comp_continuous ck mk
  have ct : Continuous θ :=
    ((continuous_const.min continuous_id).add ch).add
      (continuous_const.max (continuous_id.sub continuous_const))
  have hn (x : ℝ) (hx : x ≤ 0) : θ x = x := by
    have h : x ≤ B := hx.trans hB.le
    simp [θ,k,min_eq_right hx,min_eq_left h,max_eq_left hx,hz,max_eq_left (sub_nonpos.mpr h)]
  have hp (x : ℝ) (hx : x ∈ Icc 0 B) : θ x = f x := by
    simp [θ,k,min_eq_left hx.1,min_eq_left hx.2,max_eq_right hx.1,
      max_eq_left (sub_nonpos.mpr hx.2)]
  refine ⟨θ,ct,hn _ le_rfl,?_,hp,hn⟩
  intro x y hxy
  have h := hm.monotoneOn (mk x) (mk y)
    (max_le_max le_rfl (min_le_min hxy.le le_rfl))
  have ha := min_le_min (le_refl (0:ℝ)) hxy.le
  have hd := max_le_max (le_refl (0:ℝ)) (sub_le_sub hxy.le (le_refl B))
  by_cases hx : x < 0
  · have hh : min 0 x < min 0 y := by rw [min_eq_right hx.le]; exact lt_min hx hxy
    exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hh h) hd
  by_cases hy : B < y
  · have hh : max 0 (x-B) < max 0 (y-B) := by
      rw [max_eq_right (sub_nonneg.mpr hy.le)]
      exact max_lt (sub_pos.mpr hy) (sub_lt_sub_right hxy _)
    exact add_lt_add_of_le_of_lt (add_le_add ha h) hh
  have ix : x ∈ Icc 0 B := ⟨le_of_not_gt hx,hxy.le.trans (le_of_not_gt hy)⟩
  have iy : y ∈ Icc 0 B := ⟨ix.1.trans hxy.le,le_of_not_gt hy⟩
  rw [hp x ix,hp y iy]
  exact hm ix iy hxy

end Quadrisecants.Branches

