import Quadrisecants.BadBox
import Quadrisecants.ExteriorLift

namespace Quadrisecants.Face

open Set NormedSpace

variable {S : Type*} [TopologicalSpace S] {o : S} {σ : S → ℂ}
  {k : ℝ → S} {a b u v : ℝ}

/-- If the paths miss each other, the increment along the second path
extends an initial argument to the entire rectangle. -/
theorem box_hit (hσ : Plane o σ) (hab : a ≤ b) (huv : u ≤ v)
    (ha : ContinuousOn k (Icc a b)) (hu : ContinuousOn k (Icc u v))
    (ho : o ∉ k '' Icc a b ∪ k '' Icc u v)
    (hbad : ¬ BoundaryLift (phase σ (σ ∘ k) ∘ k) a b u v) :
    ∃ x ∈ Icc a b, ∃ t ∈ Icc u v, k x = k t := by
  by_contra hmiss
  apply hbad
  have ca : ContinuousOn (σ ∘ k) (Icc a b) :=
    (hσ.cont ho).comp ha (fun x hx => .inl ⟨x, hx, rfl⟩)
  have cu : ContinuousOn (σ ∘ k) (Icc u v) :=
    (hσ.cont ho).comp hu (fun t ht => .inr ⟨t, ht, rfl⟩)
  have hn (x) (hx : x ∈ Icc a b) (t) (ht : t ∈ Icc u v) :
      (σ ∘ k) x ≠ (σ ∘ k) t := fun he =>
    hmiss ⟨x, hx, t, ht, hσ.inj ho (.inl ⟨x, hx, rfl⟩) (.inr ⟨t, ht, rfl⟩) he⟩
  obtain ⟨F, cF, eF⟩ := exterior_increment huv cu ca hn
  have zu := left_mem_Icc.mpr huv
  have zv := right_mem_Icc.mpr huv
  have za := left_mem_Icc.mpr hab
  have zb := right_mem_Icc.mpr hab
  let p := fun x => phase σ (σ ∘ k) (k x) u
  have cp : ContinuousOn p (Icc a b) := by
    have cd : ContinuousOn (fun x => (σ ∘ k) x - (σ ∘ k) u) (Icc a b) :=
      ca.sub continuousOn_const
    exact (cd.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (hn x hx u zu))).smul cd
  have np (x) (hx : x ∈ Icc a b) : ‖p x‖ = 1 :=
    norm_normalize (sub_ne_zero.mpr (hn x hx u zu))
  obtain ⟨f, cf, ef⟩ := path_lift cp np
  let G := fun x t => F (x, t) + f x
  have ce (t) (ht : t ∈ Icc u v) : ContinuousOn (fun x => G x t) (Icc a b) :=
    (cF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hx => ⟨hx, ht⟩)).add cf
  have cv (x) (hx : x ∈ Icc a b) : ContinuousOn (G x) (Icc u v) :=
    (cF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hx, ht⟩)).add
      continuousOn_const
  have eg (x) (hx : x ∈ Icc a b) (t) (ht : t ∈ Icc u v) :
      Complex.exp (G x t * Complex.I) = (phase σ (σ ∘ k) ∘ k) x t := by
    unfold G
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, eF x hx t ht, ef x hx]
    have hp : p x ≠ 0 := norm_ne_zero_iff.mp (by rw [np x hx]; exact one_ne_zero)
    exact div_mul_cancel₀ _ hp
  exact ⟨fun x => G x u, fun x => G x v, G a, G b, ce u zu, ce v zv, cv a za, cv b zb,
    fun x hx => eg x hx u zu, fun x hx => eg x hx v zv, eg a za, eg b zb, rfl, rfl, rfl, rfl⟩

/-- When the four edges are collision-free the hit must be interior. -/
theorem box_hit_interior (hσ : Plane o σ) (hab : a ≤ b) (huv : u ≤ v)
    (ha : ContinuousOn k (Icc a b)) (hu : ContinuousOn k (Icc u v))
    (ho : o ∉ k '' Icc a b ∪ k '' Icc u v)
    (hs : ∀ x ∈ Icc a b, k x ≠ k u ∧ k x ≠ k v)
    (ht : ∀ t ∈ Icc u v, k a ≠ k t ∧ k b ≠ k t)
    (hbad : ¬ BoundaryLift (phase σ (σ ∘ k) ∘ k) a b u v) :
    ∃ x ∈ Ioo a b, ∃ t ∈ Ioo u v, k x = k t := by
  obtain ⟨x, hx, t, hy, he⟩ := box_hit hσ hab huv ha hu ho hbad
  refine ⟨x, ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩,
    t, ⟨hy.1.lt_of_ne ?_, hy.2.lt_of_ne ?_⟩, he⟩
  · exact fun e => (ht t hy).1 ((congrArg k e).trans he)
  · exact fun e => (ht t hy).2 ((congrArg k e.symm).trans he)
  · exact fun e => (hs x hx).1 (he.trans (congrArg k e.symm))
  · exact fun e => (hs x hx).2 (he.trans (congrArg k e))

end Quadrisecants.Face
