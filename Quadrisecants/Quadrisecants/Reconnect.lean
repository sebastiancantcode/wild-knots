import Quadrisecants.DiskData

/-!
# Joining the two tails of a slit through a sector

When the two ends of a simple arc are limits of a connected set,
deleting any interior point of the arc leaves the union connected.
The same holds at either endpoint without the extra set.
-/

namespace Quadrisecants.Double

open Set Metric
local notation "I" => unitInterval

variable {X : Type*} [TopologicalSpace X] {a : I → X}

omit [TopologicalSpace X] in
theorem tails (ia : Function.Injective a) {t : I} :
    range a \ {a t} = (a '' Iio t) ∪ (a '' Ioi t) := by
  ext x
  constructor
  · rintro ⟨⟨r,rfl⟩,hne⟩
    rcases lt_or_gt_of_ne (show r ≠ t from fun e => hne (congrArg a e)) with h | h
    · exact .inl ⟨r,h,rfl⟩
    · exact .inr ⟨r,h,rfl⟩
  · rintro (⟨r,hr,rfl⟩|⟨r,hr,rfl⟩)
    · exact ⟨⟨_,rfl⟩,fun e => (show r < t from hr).ne (ia e)⟩
    · exact ⟨⟨_,rfl⟩,fun e => (show t < r from hr).ne' (ia e)⟩

theorem tail_zero (ca : Continuous a) (ia : Function.Injective a) :
    IsPreconnected (range a \ {a 0}) := by
  have h : Iio (0 : I) = ∅ := eq_empty_of_forall_notMem fun x hx => not_lt_of_ge
    (show (0 : I) ≤ x from x.property.1) hx
  rw [tails ia,h,image_empty,empty_union]
  exact isPreconnected_Ioi.image a ca.continuousOn

theorem tail_one (ca : Continuous a) (ia : Function.Injective a) :
    IsPreconnected (range a \ {a 1}) := by
  have h : Ioi (1 : I) = ∅ := eq_empty_of_forall_notMem fun x hx => not_lt_of_ge
    (show x ≤ (1 : I) from x.property.2) hx
  rw [tails ia,h,image_empty,union_empty]
  exact isPreconnected_Iio.image a ca.continuousOn

theorem reconnect (ca : Continuous a) (ia : Function.Injective a)
    {L : Set X} (hl : IsPreconnected L) (h₀ : a 0 ∈ closure L) (h₁ : a 1 ∈ closure L)
    {t : I} (h0 : (0:I) < t) (h1 : t < 1) :
    IsPreconnected ((range a \ {a t}) ∪ L) := by
  let M := L ∪ {a 0,a 1}
  have hM : IsPreconnected M :=
    hl.subset_closure subset_union_left (union_subset subset_closure (pair_subset h₀ h₁))
  have u := hM.union (a 0) (show a 0 ∈ M from Or.inr (Or.inl rfl)) (mem_image_of_mem a (show (0:I) ∈ Iio t from h0))
    (isPreconnected_Iio.image a ca.continuousOn)
  have v := u.union (a 1) (show a 1 ∈ M ∪ a '' Iio t from Or.inl (Or.inr (Or.inr rfl)))
    (mem_image_of_mem a (show (1:I) ∈ Ioi t from h1))
    (isPreconnected_Ioi.image a ca.continuousOn)
  have e : (M ∪ a '' Iio t) ∪ a '' Ioi t = (range a \ {a t}) ∪ L := by
    rw [tails ia]
    have h₀' : a 0 ∈ a '' Iio t := ⟨_,h0,rfl⟩
    have h₁' : a 1 ∈ a '' Ioi t := ⟨_,h1,rfl⟩
    ext x
    simp only [M,mem_union,mem_insert_iff,mem_singleton_iff]
    rcases eq_or_ne x (a 0) with rfl | ne
    · tauto
    rcases eq_or_ne x (a 1) with rfl | ne'
    · tauto
    tauto
  exact e ▸ v

end Quadrisecants.Double
