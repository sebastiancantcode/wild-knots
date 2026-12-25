module

public import WildKnot.BlockCells
public import WildKnot.TubeLiftPatternOpenLayer
public import WildKnot.TubeLiftPatternBand

@[expose] public section

/-!
# Comparison problems on the actual open regions

The maps in `ComparisonData` are directed. The finite singular homology
of each region must inject into the chosen completed model on that region.
At a seam the injection goes from the completed model to the torus. No
identification of bases is required for this argument.
-/

namespace WildKnot.Clasp
open Topology Set TauCeti Chains Module TubeLift TubeLift.Collar PathBar
noncomputable section

variable (i : ℕ)

/-- The open region within the actual complement, mapped to the lifted
pattern model by removing the two collars and undoing the change of scale. -/
def regionEquiv (j : Fin (i+1)) :
    ContinuousMap.HomotopyEquiv (region i j) (Cyclic.Upstairs (degree i)) :=
  (openEquiv ((run i).tucked j)).trans ((run i).identify j)

abbrev regionSystem (j : Fin (i+1)) (sign : Bool) :=
  Total.complex ((Cyclic.projection (degree i)).comp (regionEquiv i j).toFun)
    Wall.epi.routes (Wall.epi.localSystem (degree i) sign).χ

def regionInto (j : Fin (i+1)) (sign : Bool) :
    MV.Into (Wall.epi.total (degree i) sign) (regionSystem i j sign) :=
  Total.into _ _ _ (regionEquiv i j)

theorem region_nonzero (j : Fin (i+1)) (sign : Bool) :
    Nontrivial (regionSystem i j sign).H₁ :=
  (regionInto i j sign).nonzero (finite_lift _ _)

/-- Exactly the remaining comparisons at a fixed exponent. -/
structure ComparisonData (A : MV.Chain) where
  cells : Carriers i
  sign : Bool
  total : MV.Into cells.D.all.complex A
  onLayer : ∀ j, MV.Into (regionSystem i j sign) (cells.onRegion (region i j)).complex
  onBand : ∀ j : Fin (i+2), MV.Into (cells.onRegion (band (stage i j))).complex
    (Wall.boundarySystem (degree i) sign).singular

namespace ComparisonData
variable {i} {A : MV.Chain} (B : ComparisonData i A)

def surface (j : Fin (i+2)) :
    MV.CutSurface (B.cells.onRegion (band (stage i j))).complex where
  X := Framing.Boundary
  torus := Wall.boundarySystem (degree i) B.sign
  compare := B.onBand j

def cut : MV.LayerCut A (i+1) where
  D := B.cells.D
  outside := B.cells.onRegion (outsideCut i)
  tail j := B.cells.onRegion (insideCut i j)
  layer j := B.cells.onRegion (region i j)
  decomposition := B.cells.decomposition
  first := by
    rw [B.cells.inter,outer_overlap]
    exact B.surface 0
  cuts j := by
    rw [B.cells.inter,region_overlap]
    exact B.surface j.succ
  total := by
    rw [B.cells.outer]
    exact B.total

include B in
theorem independent :
    ∃ f : Vec (i+1) →ₗ[Coeff] A.H₁, Function.Injective f :=
  B.cut.classes fun j => (B.onLayer j).nonzero (region_nonzero i j B.sign)

include B in
theorem lower [Module.Finite Coeff A.H₁] : i+1 ≤ finrank Coeff A.H₁ := by
  obtain ⟨f,hf⟩ := B.independent
  exact block_lower_bound (i+1) f hf
end ComparisonData

variable {X : System}

def CompareBlocks (X : System) : Prop :=
  ∀ n, Nonempty (ComparisonData n (X knot AngularAxis.standard (degree n)))

/-- Conditional result allowing infinitely many simplices in the
exterior comparison. -/
theorem excludes_round (localData : BoundedCompatible X)
    (blocks : CompareBlocks X) (round : RoundTest X)
    (L : Curves) (image : range L = range roundCircle) : ¬ Isotopic knot L := by
  intro iso
  obtain ⟨ρ,hρ,std⟩ := round L iso.isEmbedding_right image
  obtain ⟨b,hb⟩ := localData.invariance exampleBranch.valid hρ iso
  obtain ⟨sign,⟨F⟩⟩ := std _ (degree_pos b)
  let : Subsingleton (X L (.vertical ρ) (degree b)).H₁ :=
    F.trivial (Standard.singular_vanish _ _ sign)
  have hz : finrank Coeff (X L (.vertical ρ) (degree b)).H₁ = 0 :=
    finrank_zero_of_subsingleton
  have bound := (hb (degree b - 1)).1
  dsimp only at bound
  rw [Nat.sub_add_cancel (degree_pos b),hz,zero_add] at bound
  let : Module.Finite Coeff (X knot AngularAxis.standard (degree b)).H₁ :=
    localData.finite embedding exampleBranch.valid (degree_pos b)
  obtain ⟨B⟩ := blocks b
  exact Nat.not_succ_le_self b (B.lower.trans bound)

theorem image_goal_of_comparisons (localData : BoundedCompatible X)
    (blocks : CompareBlocks X) (round : RoundTest X) : ImageGoal :=
  ⟨knot,embedding,excludes_round localData blocks round⟩

end
end WildKnot.Clasp
