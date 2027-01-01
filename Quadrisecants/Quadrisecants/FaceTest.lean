import Quadrisecants.CommonAngle
import Quadrisecants.InversionChart
import Quadrisecants.RatioChart
import Quadrisecants.Face

/-!
# The face test for two paths

For a rectangle with nonvanishing boundary, the hypothesis is precisely
that its direction map admits a real argument along the whole boundary.
We never need the zeros inside the rectangle to be isolated.
-/

namespace Quadrisecants.Face

open Set

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  {o : S} {σ : S → ℂ} {α β : ℝ → S} {K : Set S} {a b u v : ℝ}

/-- A coordinate map with pole o. Its value at the pole is immaterial. -/
def Plane (o : S) (σ : S → ℂ) : Prop :=
  ∃ e : ({o}ᶜ : Set S) ≃ₜ ℂ, ∀ z : S, ∀ hz : z ≠ o, σ z = e ⟨z,hz⟩

omit [T2Space S] [CompactSpace S] in
theorem Plane.cont (h : Plane o σ) (hK : o ∉ K) : ContinuousOn σ K := by
  obtain ⟨e,he⟩ := h
  have sub : K ⊆ ({o}ᶜ : Set S) := fun _ hz heq => hK ((show _ = o from heq) ▸ hz)
  rw [continuousOn_iff_continuous_domRestrict]
  have c : Continuous (fun x : K => e ⟨x,sub x.property⟩) :=
    e.continuous.comp (continuous_subtype_val.subtype_mk _)
  exact c.congr fun x => (he x (sub x.property)).symm

omit [T2Space S] [CompactSpace S] in
theorem Plane.inj (h : Plane o σ) (hK : o ∉ K) : InjOn σ K := by
  obtain ⟨e,he⟩ := h
  intro x hx y hy hxy
  rw [he x (fun he => hK (he ▸ hx)),he y (fun he => hK (he ▸ hy))] at hxy
  exact congrArg Subtype.val (e.injective hxy)

/-- This condition only tests boxes with nonzero edge values. -/
def ZeroBoxes (σ : S → ℂ) (α β : ℝ → S) (a b u v : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
    (∀ s ∈ Icc x y, α s ≠ β u ∧ α s ≠ β v) →
    (∀ t ∈ Icc u v, α x ≠ β t ∧ α y ≠ β t) →
      BoundaryLift (phase σ (σ ∘ β) ∘ α) x y u v

theorem face_test (h : Plane o σ) (hab : a ≤ b) (huv : u ≤ v)
    (hk : IsCompact K) (ha : ContinuousOn α (Icc a b)) (h₀ : α a ∈ K)
    (hb : ContinuousOn β (Icc u v))
    (hp : o ∉ (α '' Icc a b ∪ K) ∪ β '' Icc u v)
    (hu : β u ∉ α '' Icc a b ∪ K) (hv : β v ∉ α '' Icc a b ∪ K)
    (he : ∀ t ∈ Icc u v, β t ∉ K)
    (htwo : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → α x = α y → α x ∉ β '' Icc u v)
    (hz : ZeroBoxes σ α β a b u v) :
    β v ∈ connectedComponentIn (α '' Icc a b ∪ K)ᶜ (β u) := by
  have ku := left_mem_Icc.mpr huv
  have kv := right_mem_Icc.mpr huv
  by_cases eq : β u = β v
  · rw [← eq]
    exact mem_connectedComponentIn hu
  have test : TestBoxes σ α (σ ∘ β) a b u v K := by
    intro x hx y hy hxy key
    apply hz x hx y hy hxy
    · intro s hs
      have hk' : α s ∈ α '' Icc a b ∪ K := .inl ⟨_,Icc_subset_Icc hx.1 hy.2 hs,rfl⟩
      exact ⟨fun e => hu (e ▸ hk'),fun e => hv (e ▸ hk')⟩
    · intro t ht
      rcases key with hxy'|⟨kx,ky⟩
      · have ne : α x ≠ β t := fun h' => htwo x hx y hy hxy hxy' ⟨_,ht,h'.symm⟩
        exact ⟨ne,hxy'.symm ▸ ne⟩
      · exact ⟨fun e => he _ ht (e ▸ kx),fun e => he _ ht (e ▸ ky)⟩
  have c := h.cont hp
  have i := h.inj hp
  have cb := c.comp hb (show MapsTo β (Icc u v) ((α '' Icc a b ∪ K) ∪ β '' Icc u v)
    from fun t ht => .inr ⟨_,ht,rfl⟩)
  have n (z) (hz' : z ∈ α '' Icc a b ∪ K) (t) (ht : t ∈ Icc u v)
      (e : σ z = σ (β t)) : z = β t := i (.inl hz') (.inr ⟨_,ht,rfl⟩) e
  obtain ⟨f,cf,ef⟩ := common_angle hab huv hk ha h₀ cb (c.mono subset_union_left)
    (fun z hz' => ⟨fun e => hu (n z hz' u ku e ▸ hz'),fun e => hv (n z hz' v kv e ▸ hz')⟩)
    (fun z hz' t ht e => he t ht (n z (.inr hz') t ht e ▸ hz')) test
  have miss (t) (ht : t ∈ Icc u v) : β t ≠ o := fun e => hp (.inr ⟨_,ht,e⟩)
  obtain ⟨e,he'⟩ := h
  obtain ⟨j,_,hj⟩ := inversion_chart (miss v kv) e
  obtain ⟨g,hg,eg⟩ := ratio_chart (miss v kv) e j hj (miss u ku) eq
  refine same_face ((isCompact_Icc.image_of_continuousOn ha).union hk).isClosed hu hv eq
    g hg f cf ?_
  intro z hz' hn
  have hzo : z ≠ o := fun e => hp (.inl (e ▸ hz'))
  rw [ef z hz',eg z hzo hn,← he' z hzo,← he' (β u) (miss u ku),← he' (β v) (miss v kv)]
  rfl

end Quadrisecants.Face
