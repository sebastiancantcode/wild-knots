import Quadrisecants.CutCollapse

/-!
# The finite cut generates the image group

The distinguished vertex is zero. Once its stabilizer is the whole
group, the projected boundary of every translated vertex vanishes.
The two point masses coincide, so the finitely many discarded labels
already generate the entire image group.
-/

namespace Quadrisecants.CutLabels
open Projective SupportDrop
noncomputable section

variable {G H : Type*} [Group G] [Group H] {φ : G →* H}
  {z : G → G →₀ MonoidAlgebra ℚ H} {S : Finset G} {W₀ : Subgroup H}

/-- Each element of the vertex group has a representative that fixes
the same vector under the affine action after label deletion. -/
def FixingVertex (φ : G →* H) (z : G → G →₀ MonoidAlgebra ℚ H)
    (S : Finset G) (W : Subgroup H) : Prop :=
  ∃ v : G →₀ MonoidAlgebra ℚ H, ∀ w : W,
    ∃ g, φ g = w ∧ rho φ g • v + D z S g = v

/-- A representative fixing zero has its image in the label subgroup.
The argument uses left cosets and requires no normality. -/
theorem mem_labels_of_zero (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g)
    (S : Finset G) {g : G} (hg : D z S g = 0) : φ g ∈ subgroup φ (labels z S) := by
  have e := D_boundary h S g
  dsimp only at e
  rw [hg, map_zero, map_zero, eq_comm, sub_eq_zero, eq_comm, Finsupp.single_left_inj one_ne_zero,
    QuotientGroup.eq, inv_one, one_mul] at e
  exact e

/-- In terms of representatives, membership in the distinguished
stabilizer amounts to the vanishing of the translation. -/
def ZeroStabilizer (φ : G →* H) (z : G → G →₀ MonoidAlgebra ℚ H)
    (S : Finset G) (W₀ : Subgroup H) : Prop :=
  ∀ w : H, w ∈ W₀ ↔ ∃ g, φ g = w ∧ D z S g = 0

/-- The subgroup can be constructed directly from the crossed map.
After descent to H this is precisely the stabilizer of zero. -/
def zeroGroup (φ : G →* H) (z : G → G →₀ MonoidAlgebra ℚ H) (S : Finset G) : Subgroup H :=
  (Subgroup.closure {g | D z S g = 0}).map φ

theorem zeroGroup_spec (hz : Crossed (rho φ) z) (S : Finset G) :
    ZeroStabilizer φ z S (zeroGroup φ z S) := by
  intro w
  rw [zeroGroup, Subgroup.mem_map]
  constructor
  · rintro ⟨g, hg, e⟩
    exact ⟨g, e, vanish_closure (D_crossed hz S) (fun _ h => h) hg⟩
  · rintro ⟨g, e, hg⟩
    exact ⟨g, Subgroup.subset_closure hg, e⟩

theorem ZeroStabilizer.surface (zero : ZeroStabilizer φ z S W₀) :
    subgroup φ S ≤ W₀ := by
  rw [subgroup, Subgroup.closure_le]
  rintro _ ⟨s, hs, rfl⟩
  exact (zero _).mpr ⟨s, rfl, D_generator z hs⟩

theorem ZeroStabilizer.labels (zero : ZeroStabilizer φ z S W₀)
    (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g) :
    W₀ ≤ subgroup φ (CutLabels.labels z S) := by
  intro w hw
  obtain ⟨g, rfl, hg⟩ := (zero w).mp hw
  exact mem_labels_of_zero h S hg

/-- The character test collapses the tree splitting. The finite
generating set for H is the explicit list of discarded labels. -/
theorem finite_cut (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g)
    (hi : LocallyIndicable H) (test : DetectsCharacters (subgroup φ S))
    (zero : ZeroStabilizer φ z S W₀) (split : SplitsAway (FixingVertex φ z S) W₀) :
    W₀ = ⊤ ∧ subgroup φ (labels z S) = ⊤ ∧ Group.FG H := by
  have top : W₀ = ⊤ := test.collapse hi zero.surface split (by
    rintro W ⟨v, fixes⟩ r hr
    exact vertex_fg h S v W fixes r hr)
  have gen : subgroup φ (labels z S) = ⊤ := top_unique (top ▸ zero.labels h)
  exact ⟨top, gen, Group.fg_iff.mpr ⟨_, gen, (labels z S).finite_toSet.image φ⟩⟩

end
end Quadrisecants.CutLabels
