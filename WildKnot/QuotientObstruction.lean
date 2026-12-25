module

public import WildKnot.Detection
public import WildKnot.PathBarClaspQuotient
public import WildKnot.FramingCyclic

@[expose] public section

/-!
# Detecting layers using a quotient of the fundamental group

The comparison in the layer starts with genuine singular chains of the
cyclically lifted complement. A full presentation of its group is unnecessary.
-/

namespace WildKnot.Clasp
open Topology Set Module TubeLift TauCeti
noncomputable section

structure Regions (P : Epimorphism) (A : MV.Chain) (i r : ℕ) [NeZero r] where
  cut : MV.LayerCut A i
  sign : Fin i → Bool
  compare : ∀ j, MV.Into (P.total r (sign j)) (cut.layer j).complex

variable {P : Epimorphism} {A : MV.Chain} {i r : ℕ} [NeZero r]

theorem Regions.lower (D : Regions P A i r) [Module.Finite Coeff A.H₁] :
    i ≤ finrank Coeff A.H₁ :=
  D.cut.lower fun j => (D.compare j).nonzero (P.totalNonzero r (D.sign j))

variable {X : System} {θ : ℕ → Framing} (C : Candidate θ)

/-- A finite family of maps for each block of the chosen branch. -/
def Candidate.HasRegions (P : Epimorphism) (X : System) : Prop :=
  ∀ i r : ℕ, [NeZero r] → (C.stages (i+1)).degree = r →
    Nonempty (Regions P (X C.knot AngularAxis.standard r) (i+1) r)

theorem Candidate.detected (h : Compatible X) (cuts : C.HasRegions P X) (i : ℕ) :
    i + 1 ≤ finrank Coeff (X C.knot AngularAxis.standard (C.stages (i+1)).degree).H₁ := by
  let r := (C.stages (i+1)).degree
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (C.branch.degrees (Nat.lt_succ_self i))
  let : NeZero r := ⟨hr.ne'⟩
  let : Module.Finite Coeff (X C.knot AngularAxis.standard r).H₁ :=
    h.finite C.embedding C.valid hr
  obtain ⟨B⟩ := cuts i r rfl
  exact B.lower

/-- Only the comparison in the direction from the round endpoint to its
singular chain complex is needed. -/
def RoundTest (X : System) : Prop :=
  ∀ L : Curves, IsEmbedding L → range L = range roundCircle →
    ∃ ρ, AngularAxis.valid L (.vertical ρ) ∧ ∀ r, 0 < r →
      ∃ b, Nonempty (MV.Into (X L (.vertical ρ) r) (Standard.singular ρ r b))

theorem Candidate.excludes (h : Compatible X) (cuts : C.HasRegions P X)
    (std : RoundTest X) (L : Curves) (hr : range L = range roundCircle) :
    ¬ Isotopic C.knot L := by
  intro iso
  obtain ⟨ρ,hρ,hs⟩ := std L iso.isEmbedding_right hr
  obtain ⟨b,hb⟩ := h.invariance C.valid hρ iso
  let r := (C.stages (b+1)).degree
  have hpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (C.branch.degrees (Nat.lt_succ_self b))
  obtain ⟨s,⟨f⟩⟩ := hs r hpos
  let : Subsingleton (X L (.vertical ρ) r).H₁ := f.trivial (Standard.singular_vanish ρ r s)
  have hi := (hb (r-1)).1
  dsimp only at hi
  have hz : finrank Coeff (X L (.vertical ρ) r).H₁ = 0 := finrank_zero_of_subsingleton
  rw [Nat.sub_add_cancel hpos,hz,zero_add] at hi
  exact Nat.not_succ_le_self b ((C.detected h cuts b).trans hi)

/-- The limit knot here uses the integral twists prescribed by the
peripheral character. The complement comparisons are open inputs. -/
theorem quotient_obstruction (P : Epimorphism) (χ : Framing.Character tube) (h : Compatible X)
    (cuts : (limitKnot (Framing.sequence tube χ)).HasRegions P X)
    (std : RoundTest X) : ImageGoal :=
  ⟨_,(limitKnot (Framing.sequence tube χ)).embedding,
    (limitKnot _).excludes h cuts std⟩

end
end WildKnot.Clasp
