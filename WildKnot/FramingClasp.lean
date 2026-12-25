module

public import WildKnot.FramingWallFiber
public import WildKnot.PathBarClaspCharacter

@[expose] public section

/-!
# The preferred framing of the clasp and all its lifts

Transporting the computed meridian along the boundary changes the label
only by conjugation. Its first exponent is therefore one at the marked
point, giving a concrete, normalized character and a single sequence of
framings for the construction.
-/

namespace WildKnot.Clasp.Wall

open Fox TubeLift TubeLift.Framing
open Standard (Loops loopClass winding winding_lift)
open unitInterval
noncomputable section

section Transport
variable {x b : Complement}

/-- Closing a loop by a spoke conjugates its label. -/
theorem close_label (R : PathBar.Routes b) (q : Path x x) :
    grid.atlas.hom b (R.close q) =
      grid.atlas.travel (R.go x) * grid.atlas.travel q * (grid.atlas.travel (R.go x))⁻¹ := by
  have he : R.close q = loopClass (((R.go x).trans q).trans (R.go x).symm) := by
    unfold Standard.loopClass
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl
  rw [he,Standard.loopClass,grid.atlas.hom_path,grid.atlas.travel_trans,
    grid.atlas.travel_trans,grid.atlas.travel_symm]

theorem close_exponent (R : PathBar.Routes b) (q : Path x x) (a : Bool) :
    Link.exponent a (grid.atlas.hom b (R.close q)) =
      Link.exponent a (grid.atlas.hom x (loopClass q)) := by
  rw [close_label,Standard.loopClass,grid.atlas.hom_path]
  simp only [Link.exponent_mul,Link.exponent_inv]
  abel

end Transport

namespace Fiber

theorem close_meridian (R : PathBar.Routes mark) : R.close circle = meridian := by
  apply Surface.ext parameter.symm
  · change winding along (R.close circle) = winding along (loopClass (slope 0 1))
    rw [PathBar.winding_close,slope_along]
    have h := winding_lift along circle (ContinuousMap.const I (time 1 station)) (by
      intro t
      exact (congrArg Prod.fst (parameter.symm_apply_apply (angle,(t.val : Angle)))).symm)
    apply Int.cast_injective (α := ℝ)
    simpa using h
  · change winding across (R.close circle) = winding across (loopClass (slope 0 1))
    rw [PathBar.winding_close,slope_across]
    have h := winding_lift across circle ⟨fun t => t.val,continuous_subtypeVal⟩ (by
      intro t
      exact (congrArg Prod.snd (parameter.symm_apply_apply (angle,(t.val : Angle)))).symm)
    apply Int.cast_injective (α := ℝ)
    simpa using h

abbrev base : Complement := foot tube.original tube.emb

private theorem mapped_label {y z : Boundary} (p : Path y z) (q : Path z z)
    (f : C(Boundary,Complement)) :
    grid.atlas.hom (f y) (loopClass (((p.trans q).trans p.symm).map f.continuous)) =
      grid.atlas.travel (p.map f.continuous) * grid.atlas.travel (q.map f.continuous) *
        (grid.atlas.travel (p.map f.continuous))⁻¹ := by
  rw [Path.map_trans,Path.map_trans,← Path.map_symm,Standard.loopClass,grid.atlas.hom_path,
    grid.atlas.travel_trans,grid.atlas.travel_trans,grid.atlas.travel_symm]

theorem conjugate : ∃ g : Link, grid.atlas.hom base (peripheral tube.original tube.emb meridian) =
    g * gen 2 * g⁻¹ := by
  let : PathConnectedSpace Boundary := parameter.pathConnectedSpace
  let R := PathBar.routes mark
  let p := R.go point
  let f : C(Boundary,Complement) := inclusion tube.original tube.emb
  have he : meridian = loopClass ((p.trans circle).trans p.symm) := by
    rw [← close_meridian R,Standard.loopClass,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
    rfl
  refine ⟨grid.atlas.travel (p.map f.continuous),?_⟩
  rw [he]
  exact (mapped_label p circle f).trans (congrArg
    (fun u => grid.atlas.travel (p.map f.continuous) * u * (grid.atlas.travel (p.map f.continuous))⁻¹)
    travel)

end Fiber

def coreCharacter : Character tube :=
  (Link.exponentHom false).comp (grid.atlas.hom Fiber.base)

theorem core_meridian :
    (coreCharacter (peripheral tube.original tube.emb meridian)).toAdd = 1 := by
  change Link.exponent false (grid.atlas.hom Fiber.base (peripheral tube.original tube.emb meridian)) = 1
  obtain ⟨g,hg⟩ := Fiber.conjugate
  rw [hg,Link.exponent_mul,Link.exponent_mul,Link.exponent_inv]
  have h : Link.exponent false (gen 2) = 1 := rfl
  rw [h]
  omega

/-- One sequence with the normalized meridian convention for the clasp. -/
def framing := Framing.sequence tube coreCharacter

def twistNumber := correction tube.original tube.emb coreCharacter

theorem preferred_lifts {r : ℕ} (hr : 0 < r) (g : Loops mark) :
    (pull tube coreCharacter hr (after (tube.lift r) (tube.embeds hr)
      ((r:ℤ) * twistNumber) g)).toAdd = winding across g := by
  rw [twistNumber,sequence_preferred _ _ hr (.inl core_meridian),core_meridian,mul_one]

theorem longitude_zero {r : ℕ} (hr : 0 < r) :
    (pull tube coreCharacter hr (after (tube.lift r) (tube.embeds hr)
      ((r:ℤ) * twistNumber) longitude)).toAdd = 0 := by
  rw [preferred_lifts,longitude,slope_across]

end
end WildKnot.Clasp.Wall
