module

public import WildKnot.TubeLiftPattern
public import WildKnot.PathBarTriangle
public import WildKnot.MayerBlocks
public import WildKnot.Patch

@[expose] public section

/-!
# From the pattern complement to independent block classes

The exterior in this file is defined using the concrete twelve-edge tube.
The identification of its fundamental group with the nine-relator group is
a geometric hypothesis. Given that identification, the paths, the sheet
permutation, the character and the homology calculations are linked here.
-/

namespace WildKnot.Clasp

open Topology Set TubeLift Module Chains
noncomputable section

def core : C(Angle,Solid) := tube.original.comp axis

abbrev Complement := {p : Solid // p ∉ range core}

/-- The outstanding Wirtinger identification for the actual pattern. -/
structure Presentation where
  base : Complement
  routes : PathBar.Routes base
  iso : Fox.Link ≃* PathBar.Loops base

namespace Presentation

variable (P : Presentation) (r : ℕ) [NeZero r] (rev : Bool)

theorem t_ne_signed : signed rev t ≠ 0 := by
  cases rev
  · exact t_ne
  · exact inv_ne_zero t_ne

theorem s_ne_signed : signed rev (s 1) ≠ 0 := by
  cases rev
  · exact s_ne _
  · exact inv_ne_zero (s_ne _)

/-- The B-meridian moves forward by one sheet in the chosen convention.
The two choices of meridian orientation use reciprocal characters. -/
def localSystem : Fox.System (PathBar.Loops P.base) r :=
  let D := Fox.Link.system (Fox.cyclic r) (t_ne_signed rev) (s_ne_signed rev)
  { act := fun j g => D.act j (P.iso.symm g)
    act_id := fun j => by rw [map_one,D.act_id]
    act_mul := fun j g h => by rw [map_mul,D.act_mul]
    χ := D.χ.comp P.iso.symm.toMonoidHom }

def presented : Fox.Presents (P.localSystem r rev) (Fox.cyclic r)
    (signed rev t) (signed rev (s 1)) := by
  apply Fox.Link.viaIso _ P.iso
  · intro j a
    unfold localSystem
    dsimp only
    rw [P.iso.symm_apply_apply]
    rfl
  · intro a
    simp only [localSystem,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
    exact (Fox.Link.presents _ (t_ne_signed rev) (s_ne_signed rev)).monodromy _ |>.trans
      (by simp [Fox.character])

abbrev paths := PathBar.Singular.complex P.routes (P.localSystem r rev)

def pathEquiv : (P.paths r rev).H₁ ≃ₗ[Coeff] Piece (Fox.cyclic r) rev :=
  PathBar.Singular.matrixEquiv P.routes (P.localSystem r rev) (P.presented r rev)

theorem nonzero : Nontrivial (P.paths r rev).H₁ := by
  have hn : Nontrivial (Piece (Fox.cyclic r) rev) := by
    cases rev
    · exact (Cover.both _ (NeZero.pos r)).1
    · exact (Cover.both _ (NeZero.pos r)).2
  exact (P.pathEquiv r rev).toEquiv.nontrivial

end Presentation

/-- A comparison of two degree-one models by maps and homotopies on chains. -/
structure Comparison (A B : MV.Chain) where
  forward : MV.Map A B
  backward : MV.Map B A
  left : MV.Retracts forward backward
  right : MV.Retracts backward forward

def Comparison.equiv {A B : MV.Chain} (C : Comparison A B) : A.H₁ ≃ₗ[Coeff] B.H₁ :=
  C.left.equiv C.right

/-- A simultaneous cut of one complement into a finite block and the two
remaining pieces. The actual chain comparisons are geometric inputs. There
is no hypothesis about the dimension or nonvanishing of any of these groups. -/
structure Layers (P : Presentation) (A : MV.Chain) (i r : ℕ) [NeZero r] where
  D : Cells
  reverse : Bool
  outside : D.Part
  tail : Fin (i+1) → D.Part
  layer : Fin i → D.Part
  decomposition : ∀ j, tail j.castSucc = (layer j).union (tail j.succ)
  first : MV.TorusModel r (outside.inter (tail 0)).complex
  cuts : ∀ j, MV.TorusModel r ((layer j).inter (tail j.succ)).complex
  region : ∀ j, Comparison (layer j).complex (P.paths r reverse)
  total : Comparison (outside.union (tail 0)).complex A

variable {P : Presentation} {i r : ℕ} [NeZero r] {A : MV.Chain}

def Layers.blockCut (B : Layers P A i r) [Module.Finite Coeff A.H₁] :
    MV.BlockCut i r (finrank Coeff A.H₁) where
  D := B.D
  σ := Fox.cyclic r
  reverse := B.reverse
  outside := B.outside
  tail := B.tail
  layer := B.layer
  decomposition := B.decomposition
  first := B.first
  cuts := B.cuts
  region j := (B.region j).equiv.trans (P.pathEquiv r B.reverse)
  total := B.total.equiv.trans A.coords

theorem Layers.lower (B : Layers P A i r) [Module.Finite Coeff A.H₁] :
    i ≤ finrank Coeff A.H₁ := by
  obtain ⟨f,hf⟩ := B.blockCut.block.classes (NeZero.pos r)
  simpa [Vec] using block_lower_bound i f hf

abbrev construction (θ : ℕ → Framing) := (placement tube θ).scheme

/-- This asserts the chain comparisons at the finitely many cuts of any
one block. The quantifiers concern only the specified concrete construction. -/
def LayerComparison (P : Presentation) (X : System) (θ : ℕ → Framing) : Prop :=
  ∀ u (K : Curves), IsEmbedding K → (construction θ).Branch u K →
    ∀ i : ℕ, ∀ r : ℕ, [NeZero r] → (u (i+1)).degree = r →
      Nonempty (Layers P (X K AngularAxis.standard r) (i+1) r)

variable {X : System} {θ : ℕ → Framing}

theorem realization (h : Compatible X) (cuts : LayerComparison P X θ)
    (round : RoundModel h.axes) :
    Realization (construction θ) h.axes AngularAxis.standard where
  valid _ _ _ branch := AngularAxis.branch branch
  standard := round
  blocks := by
    intro u K he hb i
    let r := (u (i+1)).degree
    have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (hb.degrees (Nat.lt_succ_self i))
    let : NeZero r := ⟨hr.ne'⟩
    obtain ⟨B⟩ := cuts u K he hb i r rfl
    let : Module.Finite Coeff (X K AngularAxis.standard r).H₁ :=
      h.finite he (AngularAxis.branch hb) hr
    change Nonempty (Block (i+1) r
      (finrank Coeff (X K AngularAxis.standard (r-1+1)).H₁))
    rw [Nat.sub_add_cancel hr]
    exact ⟨B.blockCut.block⟩

theorem obstruction (h : Compatible X) (cuts : LayerComparison P X θ)
    (round : RoundModel h.axes) : ImageGoal :=
  reduction_image _ _ _ (realization h cuts round)

end
end WildKnot.Clasp
