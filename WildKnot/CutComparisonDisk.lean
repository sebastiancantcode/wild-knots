module

public import WildKnot.CutComparison
public import WildKnot.Singular

@[expose] public section

/-!
# Disk version of the finite cut criterion

Take the singular chain model in the Euclidean cylinder. The unpunctured
upper half-spaces admit explicit cone contractions in all degrees.
-/

namespace WildKnot.Cut

open Standard Singular
noncomputable section

def rim : Set Disk := {z | ‖z.val‖ = 1}

abbrev diskChains := model diskIncl

/-- The remaining relative calculation for the complement of one proper line. -/
def SingleLine {η : ℝ} (L : Line Disk η) (n : ℕ) : Prop :=
  ∀ b, diskChains.Kills n (L.V b) (side rim (b+2*η)) (L.V b) (side rim (b+2*η))

variable {r : ℕ} {η : ℝ} {L : Line Disk η} {A : Deck.Skeleton r}

theorem Comparisons.disk_cuts (F : Comparisons diskChains L rim A)
    (P : diskChains.Subdivision) (hr : 0 < r) (hη : (r : ℝ)*η ≤ 1/32)
    (single : ∀ n ≤ 2, SingleLine L n) : A.Cuts :=
  F.cuts P hr hη upper_acyclic single

theorem Comparisons.disk_acyclic (F : Comparisons diskChains L rim A)
    (P : diskChains.Subdivision) (hr : 0 < r) (hη : (r : ℝ)*η ≤ 1/32)
    (single : ∀ n ≤ 2, SingleLine L n) :
    Function.Surjective A.cells.d₁.linear ∧
    Function.Exact A.cells.d₂.linear A.cells.d₁.linear ∧
    Function.Exact (A.d₃.down.twist A.k₃).linear A.cells.d₂.linear :=
  (F.disk_cuts P hr hη single).acyclic

end
end WildKnot.Cut
