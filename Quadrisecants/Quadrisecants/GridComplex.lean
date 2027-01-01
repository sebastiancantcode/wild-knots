import Quadrisecants.GridSupports
import Quadrisecants.GridSpaceFilling
import Quadrisecants.GridSupportBoundary

/-! The ordinary integral complex of dyadic chains with bounded support. -/
namespace Quadrisecants.LiftedSplit.Grid
open Mesh Set Filter
noncomputable section

def complex : GridComplex where
  cubes := cubeSupports
  faces := faceSupports
  edges := edgeSupports
  d₃ := Mesh.lift (boundaryOver (M := ℤ) ℤ).toAddMonoidHom
  d₂ := Mesh.lift faceBoundary.toAddMonoidHom
  d₁ := Mesh.lift edgeBoundary.toAddMonoidHom
  cube := by
    intro U x h
    exact chains_map (r := refineCube.toAddMonoidHom) (s := refineFace.toAddMonoidHom)
      (B := fun n => supportSubgroup (cell n) U)
      (C := fun n => supportSubgroup (faceCell n) U)
      (boundaryOver ℤ).toAddMonoidHom boundary_refineCube
      (fun _ _ hw => SupportedIn.cube_boundary ℤ hw) h
  face := by
    intro U x h
    exact chains_map (r := refineFace.toAddMonoidHom) (s := refineEdge.toAddMonoidHom)
      (B := fun n => supportSubgroup (faceCell n) U)
      (C := fun n => supportSubgroup (edgeCell n) U)
      faceBoundary.toAddMonoidHom faceBoundary_refineFace
      (fun _ _ hw => SupportedIn.face_boundary ℤ hw) h
  zero₂ := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun i => faceBoundary_boundary (f i)
  zero₁ := by
    intro x
    induction x using Germ.inductionOn with
    | _ f =>
      apply Germ.coe_eq.mpr
      exact Eventually.of_forall fun i => edgeBoundary_faceBoundary (f i)

theorem dyadic : Dyadic complex :=
  ⟨fun _ _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ => rfl,fun _ => rfl⟩

abbrev edgeSeq := ℕ → Edge →₀ ℤ

theorem edges (U : Set Space) (z) : z ∈ complex.edges.part U ↔
    ∃ a : edgeSeq, Germ.ofFun a = z ∧
    ∀ᶠ n in atTop, a (n+1) = refineEdge (a n) ∧ SupportedIn (edgeCell n) U (a n) :=
  Iff.rfl

theorem d₁ (a : edgeSeq) :
    complex.d₁ (Germ.ofFun a) = Germ.ofFun (fun i => edgeBoundary (a i)) := rfl

end
end Quadrisecants.LiftedSplit.Grid
