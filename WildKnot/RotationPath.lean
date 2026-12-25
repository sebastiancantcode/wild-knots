module

public import WildKnot.RotationExterior
public import WildKnot.PathBar
public import WildKnot.Patch

@[expose] public section

/-!
# The round endpoint, with either orientation

The longitude can be measured in the angular coordinate assigned by any
relabeling of the vertical axis. Such a coordinate is constant on the
meridian, so it contributes zero to the winding number of that loop.
This proves vanishing for the path model of the actual complement.
-/

namespace WildKnot.Standard

open Topology Set unitInterval
noncomputable section

/-- Angular coordinate used by the auxiliary vertical axis. -/
def relabeled (ρ : Circle ≃ₜ Circle) : C(Exterior, Angle) where
  toFun p := Placement.param (ρ (angles p).1)
  continuous_toFun := by fun_prop

variable (ρ : Circle ≃ₜ Circle)

theorem relabeled_eq (p : Exterior) :
    relabeled ρ p = (AngularAxis.vertical ρ).angle p.val := by
  rw [AngularAxis.angle, AngularAxis.dir_eq p.property.1]
  rfl

theorem relabeled_meridian : winding (relabeled ρ) meridian = 0 := by
  obtain ⟨a,ha⟩ := QuotientAddGroup.mk_surjective (relabeled ρ base)
  have h (t : I) : (a : Angle) = relabeled ρ (rotate 0 1 t) := by
    rw [ha]
    have e : Placement.param (angles (rotate 0 1 t)).1 = Placement.param (angles base).1 := by
      change aroundAxis (position (_, _)) = aroundAxis (position (0,0))
      rw [aroundAxis_position,aroundAxis_position]
      simp
    change Placement.param (ρ (angles base).1) = Placement.param (ρ (angles (rotate 0 1 t)).1)
    rw [Placement.param.injective e]
  have H := winding_lift (relabeled ρ) (rotate 0 1) (ContinuousMap.const I a) h
  apply Int.cast_injective (α := ℝ)
  simpa [meridian] using H

theorem signed_ne (b : Bool) : signed b t ≠ 0 := by
  cases b
  · exact t_ne
  · exact inv_ne_zero t_ne

theorem signed_nontrivial (b : Bool) : signed b t ≠ 1 := by
  cases b
  · exact Torus.meridian
  · exact inv_ne_one.mpr Torus.meridian

/-- The oriented meridian coefficient is t or its inverse. The angular
transport is computed directly from the relabeled auxiliary angle. -/
def oriented (r : ℕ) (b : Bool) : Fox.System (Loops base) 1 where
  act j _ := j
  act_id _ := rfl
  act_mul _ _ _ := rfl
  χ := character base (relabeled ρ) aroundCore (signed_ne b) (s_ne r)

theorem oriented_meridian (r : ℕ) (b : Bool) :
    (oriented ρ r b).χ meridian = signed b t := by
  change signed b t ^ winding aroundCore meridian * s r ^ winding (relabeled ρ) meridian = _
  rw [relabeled_meridian,meridian,rotated_core,zpow_one,zpow_zero,mul_one]

def contract_oriented (r : ℕ) (b : Bool) : Fox.System.Contracted (oriented ρ r b).bar :=
  (oriented ρ r b).contract meridian (fun g => loop_comm g meridian) (fun _ => rfl)
    (by rw [oriented_meridian]; exact signed_nontrivial _)

/-- Vanishing holds for every choice of paths from the basepoint. -/
theorem path_vanish (R : PathBar.Routes base) (r : ℕ) (b : Bool) :
    Subsingleton (PathBar.complex R (oriented ρ r b)).H₁ := by
  let : Subsingleton (oriented ρ r b).bar.H₁ := (contract_oriented ρ r b).acyclic
  exact (PathBar.equiv R (oriented ρ r b)).injective.subsingleton

def routes : PathBar.Routes base :=
  @PathBar.routes Exterior _ exterior_pathConnected base

abbrev paths (r : ℕ) (b : Bool) := PathBar.complex routes (oriented ρ r b)

theorem paths_zero (r : ℕ) (b : Bool) : Subsingleton (paths ρ r b).H₁ :=
  path_vanish ρ routes r b

/-- The remaining comparison for a proposed complement theory at a smooth
round endpoint, in ordinary path coordinates on that same complement. -/
def RoundComparison (X : WildKnot.System) : Prop :=
  ∀ (L : Curves), IsEmbedding L → range L = range roundCircle →
    ∀ ρ, AngularAxis.valid L (.vertical ρ) → ∀ r, 0 < r →
      ∃ b : Bool, Nonempty ((X L (.vertical ρ) r).H₁ ≃ₗ[Coeff] (paths ρ r b).H₁)

theorem RoundComparison.model {X : WildKnot.System} (hc : RoundComparison X)
    (h : Compatible X) : RoundModel h.axes := by
  intro L he hr
  obtain ⟨p,hp⟩ := AngularAxis.round he hr
  refine ⟨.vertical p,hp,fun r => ?_⟩
  obtain ⟨b,⟨e⟩⟩ := hc L he hr p hp _ (Nat.succ_pos r)
  let : Module.Finite Coeff (X L (.vertical p) (r+1)).H₁ :=
    h.finite he hp (Nat.succ_pos r)
  let : Subsingleton (paths p (r+1) b).H₁ := paths_zero p _ b
  let : Subsingleton (Torus.H₁ t (s (r+1))) := Torus.acyclic _ Torus.meridian
  exact ⟨((X L (.vertical p) (r+1)).coords.symm.trans e).trans
    (LinearEquiv.ofSubsingleton _ _)⟩

end
end WildKnot.Standard
