import Quadrisecants.CompactArcCut

/-!
# The homological hypotheses for a complement calculation

The two functors are ordinary integral homology in degrees one and two.
All inclusion maps go in the direction of the indicated subset relation.
The hypotheses below isolate exactness and the computation at a point
from the subsequent arguments for a compact set.
-/

namespace Quadrisecants.Complement
open Set Metric
noncomputable section
universe u v

/-- An additive functor of subsets and inclusion maps. -/
structure Groups (E : Type u) where
  H : Set E → Type v
  group : ∀ S, AddCommGroup (H S)
  map : ∀ {S T}, S ⊆ T → H S →+ H T
  ident : ∀ S (x : H S), map (Subset.refl S) x = x
  comp : ∀ {S T U} (s : S ⊆ T) (t : T ⊆ U) (x : H S), map t (map s x) = map (s.trans t) x

attribute [instance] Groups.group

variable {E : Type u}

namespace Groups
variable (F : Groups E)

abbrev res {A B : Set E} (h : A ⊆ B) := F.map (compl_subset_compl.mpr h)

theorem res_comp {A B C : Set E} (s : A ⊆ B) (t : B ⊆ C) (x : F.H Cᶜ) :
    F.res s (F.res t x) = F.res (s.trans t) x :=
  F.comp _ _ _

/-- Vanishing at one point is witnessed in a neighborhood of that point.
This is the continuity property for the increasing open union of the
complements of compact neighborhoods relative to K. -/
def LocalZero [TopologicalSpace E] : Prop :=
  ∀ {K : Set E}, IsCompact K → ∀ (w : F.H Kᶜ) (x : E) (hx : x ∈ K),
    F.res (singleton_subset_iff.mpr hx) w = 0 →
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ F.res (inter_subset_left (t := U)) w = 0

def Separated [TopologicalSpace E] : Prop :=
  ∀ {A B : Set E}, IsCompact A → IsCompact B → (A ∩ B).Subsingleton →
    ∀ w : F.H (A ∪ B)ᶜ, F.res subset_union_left w = 0 →
      F.res subset_union_right w = 0 → w = 0

variable [TopologicalSpace E]

theorem zero_of_points (localZero : F.LocalZero) (sep : F.Separated)
    (empty : Subsingleton (F.H ∅ᶜ))
    {K : Set ℝ} {f : ℝ → E} (hk : IsCompact K) (hf : ContinuousOn f K)
    (inj : InjOn f K) (w : F.H (f '' K)ᶜ)
    (zero : ∀ t (ht : t ∈ K),
      F.res (singleton_subset_iff.mpr (mem_image_of_mem f ht)) w = 0) :
    w = 0 := by
  let P (A : Set ℝ) := ∀ s : A ⊆ K, F.res (image_mono s) w = 0
  have base : P ∅ := by
    intro s
    have sub : Subsingleton (F.H (f '' ∅)ᶜ) := by rwa [image_empty]
    exact sub.elim _ _
  suffices h : P K by
    exact (F.ident _ w).symm.trans (h Subset.rfl)
  apply CompactArc.binary_induction hk P base
  · intro A B ha hb s cut pa pb t
    have a := subset_union_left.trans s
    have b := subset_union_right.trans s
    have c : ((f '' A) ∩ (f '' B)).Subsingleton := by
      rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,e⟩⟩ _ ⟨⟨z,hz,rfl⟩,⟨u,hu,e'⟩⟩
      exact congrArg f (cut ⟨hx,inj (b hy) (a hx) e ▸ hy⟩ ⟨hz,inj (b hu) (a hz) e' ▸ hu⟩)
    suffices aux : ∀ v : f '' (A ∪ B) ⊆ f '' K, F.res v w = 0 from aux _
    rw [image_union]
    intro v
    apply sep (ha.image_of_continuousOn (hf.mono a))
      (hb.image_of_continuousOn (hf.mono b)) c
    · rw [res_comp]
      exact pa a
    · rw [res_comp]
      exact pb b
  · intro t ht
    obtain ⟨U,op,mem,h⟩ := localZero (hk.image_of_continuousOn hf) w (f t)
      (mem_image_of_mem f ht) (zero t ht)
    obtain ⟨V,ov,sub⟩ := (continuousOn_iff'.mp hf U op)
    have hV : t ∈ V := by
      have hh : t ∈ f ⁻¹' U ∩ K := ⟨mem,ht⟩
      rw [sub] at hh
      exact hh.1
    refine ⟨V,ov,hV,?_⟩
    intro A hA _ hV' s
    have inc : f '' A ⊆ (f '' K) ∩ U := by
      rintro _ ⟨x,hx,rfl⟩
      refine ⟨mem_image_of_mem f (hA hx),?_⟩
      have hh : x ∈ V ∩ K := ⟨hV' hx,hA hx⟩
      rw [← sub] at hh
      exact hh.1
    exact (F.res_comp inc inter_subset_left w).symm.trans (by rw [h,map_zero])

end Groups
end
end Quadrisecants.Complement
