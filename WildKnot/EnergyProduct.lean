module

public import WildKnot.Linearity
public import Mathlib.Topology.Baire.CompleteMetrizable

@[expose] public section

/-! # Scaling and products of complete energy filtrations -/

namespace WildKnot.Chains
open TauCeti Topology Filter HahnSeries
noncomputable section

variable {ι κ : Type*} (w : ι → ℝ) (v : κ → ℝ)

def scale (n : ℤ) := scalar w (single n 1)

theorem scale_shift (n : ℤ) :
    Shifts (filtration w) (filtration w) (scale w n) (n : ℝ) := by
  have h := scalar_shift (w := w) (single n 1)
  rwa [order_single one_ne_zero] at h

theorem scale_inverse (n : ℤ) (x : Expanded w) : scale w n (scale w (-n) x) = x := by
  apply ext_coord
  intro i
  simp [scale,← mul_assoc,single_mul_single]

def productLevel (a : ℝ) : AddSubgroup (Expanded w × Expanded v) :=
  (filtration w a).prod (filtration v a)

theorem productEnergy : IsEnergyFiltration (productLevel w v) where
  antitone _ _ h _ hx :=
    ⟨(energy w).antitone h hx.1,(energy v).antitone h hx.2⟩
  exists_mem x := by
    obtain ⟨a,ha⟩ := (energy w).exists_mem x.1
    obtain ⟨b,hb⟩ := (energy v).exists_mem x.2
    exact ⟨min a b,(energy w).antitone (min_le_left _ _) ha,
      (energy v).antitone (min_le_right _ _) hb⟩
  hasBasis_nhds_zero := by
    rw [show (0 : Expanded w × Expanded v) = (0,0) from rfl,nhds_prod_eq]
    apply ((energy w).hasBasis_nhds_zero.prod (energy v).hasBasis_nhds_zero).to_hasBasis
    · rintro ⟨a,b⟩ _
      exact ⟨max a b,trivial,fun _ hx => ⟨(energy w).antitone (le_max_left _ _) hx.1,
        (energy v).antitone (le_max_right _ _) hx.2⟩⟩
    · intro a _
      exact ⟨(a,a),⟨trivial,trivial⟩,Set.Subset.rfl⟩

end
end WildKnot.Chains
