import Quadrisecants.Cone

/-!
# Compact chart footprint of a parameter set

The extra point on the top edge ensures nonemptiness without adding
any contact on the horizontal axis.
-/

namespace Quadrisecants.Footprint

open Set Realize Cone

variable {E : Type*}

def trace (φ : Coord → Coord → E) (h : ℝ → E) (K : Set ℝ) : Set (ℝ × ℝ) :=
  insert (0,1) {p | ∃ (x y : Coord) (t : ℝ), t ∈ K ∧ h t = φ x y ∧
    p = ((x : ℝ),(y : ℝ))}

theorem nonempty (φ : Coord → Coord → E) (h : ℝ → E) (K : Set ℝ) :
    (trace φ h K).Nonempty :=
  insert_nonempty _ _

variable {φ : Coord → Coord → E} {h : ℝ → E} {K : Set ℝ}

theorem mem {t : ℝ} {x y : Coord} (ht : t ∈ K) (he : h t = φ x y) :
    ((x : ℝ),(y : ℝ)) ∈ trace φ h K :=
  mem_insert_of_mem _ ⟨x, y, t, ht, he, rfl⟩

theorem compact [NormedAddCommGroup E] (hφ : Chart φ) (hk : IsCompact K) (hh : ContinuousOn h K) :
    IsCompact (trace φ h K) := by
  let A := Function.uncurry φ ⁻¹' (h '' K)
  let f : Coord × Coord → ℝ × ℝ := fun z => (z.1.val,z.2.val)
  have ha : IsClosed A := (hk.image_of_continuousOn hh).isClosed.preimage hφ.continuous
  have hf : Continuous f := continuous_fst.subtype_val.prodMk continuous_snd.subtype_val
  have he : trace φ h K = insert (0,1) (f '' A) := by
    apply congrArg (insert ((0,1) : ℝ × ℝ))
    apply Subset.antisymm
    · rintro _ ⟨x, y, t, ht, hxy, rfl⟩
      exact ⟨(x,y), ⟨t, ht, hxy⟩, rfl⟩
    · rintro _ ⟨⟨x,y⟩, ⟨t, ht, hxy⟩, rfl⟩
      exact ⟨x, y, t, ht, hxy, rfl⟩
  rw [he]
  exact (ha.isCompact.image hf).insert _

theorem axis {x : Coord} :
    ((x : ℝ),0) ∈ trace φ h K ↔ ∃ t ∈ K, h t = φ x ⟨0, by simp⟩ := by
  constructor
  · rintro (he | ⟨u, v, t, ht, hxy, he⟩)
    · exact (zero_ne_one (congrArg Prod.snd he : (0 : ℝ) = 1)).elim
    · have hx : x = u := Subtype.ext (congrArg Prod.fst he)
      have hy : (⟨0, by simp⟩ : Coord) = v := Subtype.ext (congrArg Prod.snd he)
      exact ⟨t, ht, by rw [hx, hy]; exact hxy⟩
  · rintro ⟨t, ht, he⟩
    exact mem ht he

end Quadrisecants.Footprint
