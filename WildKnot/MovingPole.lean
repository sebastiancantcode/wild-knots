module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

/-!
# Paths through an open family of path-connected sets

For a moving point in the complement of a knot, the time coordinate is
allowed to change speed. It suffices to join the prescribed endpoints in
the total open set of admissible pairs. This avoids any continuous choice
of points in the individual fibers.
-/

namespace WildKnot.MovingPole
open Filter Set Topology unitInterval

/-- Reachability in the total space is constant on each fiber, then
locally constant in the base by openness and local path connectedness. -/
theorem joinedIn_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyPathConnectedSpace X] [PreconnectedSpace X]
    (U : Set (X × Y)) (ho : IsOpen U)
    (hf : ∀ x : X, IsPathConnected {y : Y | (x,y) ∈ U})
    {a b : X × Y} (ha : a ∈ U) (hb : b ∈ U) : JoinedIn U a b := by
  let P (x : X) := ∃ y, JoinedIn U a (x,y)
  have fixed (x : X) (y : Y) (h : (x,y) ∈ U) : P x ↔ JoinedIn U a (x,y) := by
    refine ⟨?_,fun j => ⟨y,j⟩⟩
    rintro ⟨z,hz⟩
    have j := (hf x).joinedIn z hz.target_mem y h
    exact hz.trans ((j.map (f := fun v => (x,v))
      (continuous_const.prodMk continuous_id).continuousOn).mono (image_subset_iff.mpr
        fun _ hv => hv))
  have loc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨y,hy⟩ := (hf x).nonempty
    let i : X → X × Y := fun t => (t,y)
    have ci : Continuous i := continuous_id.prodMk continuous_const
    obtain ⟨V,⟨op,hx,hV⟩,sub⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
      ((ho.preimage ci).mem_nhds (show i x ∈ U from hy))
    filter_upwards [op.mem_nhds hx] with t ht
    have j : JoinedIn U (x,y) (t,y) :=
      ((hV.joinedIn x hx t ht).map ci.continuousOn).mono (image_subset_iff.mpr sub)
    rw [propext (fixed t y j.target_mem),propext (fixed x y j.source_mem)]
    exact propext ⟨fun h => h.trans j.symm,fun h => h.trans j⟩
  have hPa : P a.1 := ⟨a.2,JoinedIn.refl ha⟩
  exact (fixed b.1 b.2 hb).mp ((loc.apply_eq_of_preconnectedSpace a.1 b.1) ▸ hPa)

end WildKnot.MovingPole
