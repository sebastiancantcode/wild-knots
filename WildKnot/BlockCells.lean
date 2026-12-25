module

public import WildKnot.BlockGeometry
public import WildKnot.FramingCoefficients
public import WildKnot.PathBarCoefficients
public import WildKnot.BoundedCompatible

@[expose] public section

/-!
# Decomposing cells subordinate to the actual open cuts

For each fixed finite block there is an open cover with a simple
subordination condition. The same chain complex can therefore be cut
at every seam of the block. The finite singular models for the pieces
and the tori are fixed by the geometry and the chosen sign.
-/

namespace WildKnot.Clasp
open TubeLift TubeLift.Collar Topology Set Chains Module TauCeti
noncomputable section

variable (i : ℕ)

/-- At each seam the support lies outside the inner closed cylinder or
inside the open torus. -/
def Small (S : Set (ℂ × ℝ)) : Prop :=
  S ⊆ complement ∧ ∀ j : Fin (i+2),
    S ⊆ (closedCore (stage i j))ᶜ ∨ S ⊆ interior (range (stage i j).chart)

theorem open_complement : IsOpen complement :=
  AngularAxis.standard.isOpen.sdiff (isCompact_range knot.continuous).isClosed

theorem small_cover (p : ℂ × ℝ) (hp : p ∈ complement) :
    ∃ S, IsOpen S ∧ p ∈ S ∧ Small i S := by
  classical
  let B (j : Fin (i+2)) := if p ∈ closedCore (stage i j)
    then interior (range (stage i j).chart) else (closedCore (stage i j))ᶜ
  have ho (j) : IsOpen (B j) := by
    unfold B
    split
    · exact isOpen_interior
    · exact (closed_core _).isOpen_compl
  have hm (j) : p ∈ B j := by
    unfold B
    split
    · exact core_inside _ (by assumption)
    · exact (by assumption : p ∉ closedCore _)
  refine ⟨complement ∩ ⋂ j, B j,open_complement.inter (isOpen_iInter_of_finite ho),
    ⟨hp,mem_iInter.mpr hm⟩,inter_subset_left,?_⟩
  intro j
  have hs := inter_subset_right (s := complement) (t := ⋂ j, B j) |>.trans (iInter_subset B j)
  unfold B at hs
  split at hs
  · exact Or.inr hs
  · exact Or.inl hs

theorem Small.outer {i : ℕ} {S : Set (ℂ × ℝ)} (h : Small i S) :
    S ⊆ outsideCut i ∨ S ⊆ insideCut i 0 := by
  rcases h.2 0 with left | right
  · exact Or.inl fun _ hx => ⟨(h.1 hx).1,left hx⟩
  · exact Or.inr fun _ hx => ⟨right hx,(h.1 hx).2⟩

theorem Small.pieces {i : ℕ} {S : Set (ℂ × ℝ)} (h : Small i S) (j : Fin (i+1)) :
    S ⊆ insideCut i j.castSucc ↔ S ⊆ region i j ∨ S ⊆ insideCut i j.succ := by
  constructor
  · intro hs
    rcases h.2 j.succ with left | right
    · exact Or.inl fun _ hx => ⟨(hs hx).1,left hx⟩
    · exact Or.inr fun _ hx => ⟨right hx,(h.1 hx).2⟩
  · rw [← region_cover i j]
    exact fun h => h.elim (fun hs => hs.trans subset_union_left)
      (fun hs => hs.trans subset_union_right)

/-- The carrier of each simplex is its image in the complement. The
incidence inclusions are needed only for nonzero combined coefficients. -/
structure Carriers where
  D : Cells
  supp₂ : D.I₂ → Set (ℂ × ℝ)
  supp₁ : D.I₁ → Set (ℂ × ℝ)
  supp₀ : D.I₀ → Set (ℂ × ℝ)
  face₂ : ∀ a b, D.d₂.entry a b ≠ 0 → supp₁ b ⊆ supp₂ a
  face₁ : ∀ a b, D.d₁.entry a b ≠ 0 → supp₀ b ⊆ supp₁ a
  small₂ : ∀ a, Small i (supp₂ a)
  small₁ : ∀ a, Small i (supp₁ a)
  small₀ : ∀ a, Small i (supp₀ a)

namespace Carriers
variable {i} (C : Carriers i)

def onRegion (S : Set (ℂ × ℝ)) : C.D.Part where
  S₂ := {a | C.supp₂ a ⊆ S}
  S₁ := {a | C.supp₁ a ⊆ S}
  S₀ := {a | C.supp₀ a ⊆ S}
  face₂ a ha b h := (C.face₂ a b h).trans ha
  face₁ a ha b h := (C.face₁ a b h).trans ha

private theorem extPart {D : Cells} {U V : D.Part} (h₂ : U.S₂ = V.S₂)
    (h₁ : U.S₁ = V.S₁) (h₀ : U.S₀ = V.S₀) : U = V := by
  cases U
  cases V
  congr

theorem inter (A B : Set (ℂ × ℝ)) :
    (C.onRegion A).inter (C.onRegion B) = C.onRegion (A ∩ B) := by
  apply extPart <;> ext a <;> exact subset_inter_iff.symm

theorem outer :
    (C.onRegion (outsideCut i)).union (C.onRegion (insideCut i 0)) = C.D.all := by
  apply extPart
  · exact eq_univ_of_forall fun a => (C.small₂ a).outer
  · exact eq_univ_of_forall fun a => (C.small₁ a).outer
  · exact eq_univ_of_forall fun a => (C.small₀ a).outer

theorem decomposition (j : Fin (i+1)) :
    C.onRegion (insideCut i j.castSucc) =
      (C.onRegion (region i j)).union (C.onRegion (insideCut i j.succ)) := by
  exact extPart (Set.ext fun a => (C.small₂ a).pieces j)
    (Set.ext fun a => (C.small₁ a).pieces j) (Set.ext fun a => (C.small₀ a).pieces j)

end Carriers
end
end WildKnot.Clasp
