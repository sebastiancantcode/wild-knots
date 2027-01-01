import Quadrisecants.CutImage
import Quadrisecants.SecantImages

/-!
# Using the same surface in two complements

In the complement of the whole arc a character of the inside group
vanishing on the surface extends by the trivial character outside.
In the local complement the action with deleted coordinates extends
by the linear action outside. The two outside groups may differ.
-/

namespace Quadrisecants.CutLabels
noncomputable section

variable {G S O P : Type*} [Group G] [Group S] [Group O] [Group P]

def GluesCharacters (a : G →* P) (b : O →* P) (i : S →* G) (j : S →* O) : Prop :=
  ∀ (u : G →* Multiplicative ℤ) (v : O →* Multiplicative ℤ),
    u.comp i = v.comp j → ∃ w : P →* Multiplicative ℤ, w.comp a = u ∧ w.comp b = v

theorem test_of_gluing {a : G →* P} {b : O →* P} {i : S →* G} {j : S →* O}
    (glue : GluesCharacters a b i j) (acyclic : ∀ w : P →* Multiplicative ℤ, w = 1)
    (L : Finset G) (surf : ∀ s, i s ∈ Subgroup.closure (L : Set G)) :
    ∀ χ : G →* Multiplicative ℤ, (∀ s ∈ L, χ s = 1) → χ = 1 := by
  intro χ zero
  have sub : Subgroup.closure (L : Set G) ≤ χ.ker := by
    rw [Subgroup.closure_le]
    exact fun s hs => MonoidHom.mem_ker.mpr (zero s hs)
  have agree : χ.comp i = (1 : O →* Multiplicative ℤ).comp j :=
    MonoidHom.ext fun s => MonoidHom.mem_ker.mp (sub (surf s))
  obtain ⟨w, h, _⟩ := glue χ 1 agree
  rw [← h, acyclic w]
  rfl

end
end Quadrisecants.CutLabels

namespace Quadrisecants.Family.Patch.Moving
open Set Metric Trace SupportDrop CutLabels
noncomputable section

variable {E ι H S C R P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U : Set E} {w : Window K} {P₀ : Patch w L U} {ε : ℝ}
    (m : P₀.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} (s : O ⊆ ball (0 : E) ε)
    [LocallyPathConnectedSpace ↥O] {o : O} {V : ι → Set ↥O}
    (F : BasedFrame o V) [Group H] [Group S] [Group C] [Group R] [Group P]

include m h c s

/-- Finite generation for the local range given the source atlas,
the two gluing properties, the finite cut and the external group inputs. -/
theorem finite_range {φ : FundamentalGroup ↥O o →* H} {ψ : C →* H}
    {i : S →* FundamentalGroup ↥O o} {j : S →* C}
    {a : FundamentalGroup ↥O o →* P} {b : R →* P} {k : S →* R}
    (A : F.Presentation (rho φ) (restricted (Patch.mapPoint P₀) (Patch.solid P₀) O))
    (agree : φ.comp i = ψ.comp j)
    (localGlue : Glues φ ψ i j (FundamentalGroup ↥O o →₀ MonoidAlgebra ℚ H))
    (wholeGlue : GluesCharacters a b i k) (acyclic : ∀ χ : P →* Multiplicative ℤ, χ = 1)
    (T : Finset (FundamentalGroup ↥O o))
    (surf : ∀ t, i t ∈ Subgroup.closure (T : Set (FundamentalGroup ↥O o)))
    (hi : LocallyIndicable φ.range) (tree : TreeInput (FundamentalGroup ↥O o) φ.range) :
    Group.FG φ.range :=
  finite_of_descent F A (m.transfer h c s A) agree localGlue T surf
    (test_of_gluing wholeGlue acyclic T surf) hi tree

end
end Quadrisecants.Family.Patch.Moving
