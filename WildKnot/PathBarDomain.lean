module

public import WildKnot.PathBarInterior
public import WildKnot.TubeLiftPattern
public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

@[expose] public section

/-!
# Intrinsic interiors of nested tubes

Brouwer invariance of domain transports the interior computation from the
standard solid torus to every embedded copy. This includes each stage of a
branch, each lifted clasp tube, and each adjusted and rescaled insertion.
-/

namespace WildKnot.TubeLift
open Set Topology
noncomputable section

/-- The transverse open disk parametrizes precisely the ambient interior. -/
theorem solid_mem_interior {e : Solid → ℂ × ℝ} (he : IsEmbedding e) (x : Solid) :
    e x ∈ interior (range e) ↔ dist x.2 Standard.center < 1 := by
  rw [← Standard.chart_mem_interior]
  let a := Standard.chart_emb.toHomeomorph
  let b := he.toHomeomorph
  have h := (a.symm.trans b).coe_apply_mem_interior_iff
    (E := ℂ × ℝ) (F := ℂ × ℝ) rfl (a x)
  rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply] at h
  exact h

/-- For an embedding in the interior of a solid torus, the same statement
holds in the relative topology of the ambient solid torus. -/
theorem relative_mem_interior {e : Solid → Solid} (he : IsEmbedding e)
    (inside : ∀ p, dist (e p).2 Standard.center < 1) (x : Solid) :
    e x ∈ interior (range e) ↔ dist x.2 Standard.center < 1 := by
  rw [← Standard.chart_mem_interior_image (inside x),← range_comp]
  exact solid_mem_interior (Standard.chart_emb.comp he) x

namespace Stage
variable (s : Stage)

theorem chart_mem_interior (x : Solid) :
    s.chart x ∈ interior (range s.chart) ↔ dist x.2 Standard.center < 1 :=
  solid_mem_interior s.emb x

theorem inner_eq : s.inner = interior (range s.chart) := by
  ext p
  constructor
  · rintro ⟨x,rfl,h⟩
    exact (s.chart_mem_interior x).mpr h
  · intro h
    obtain ⟨x,rfl⟩ := interior_subset h
    exact ⟨x,rfl,(s.chart_mem_interior x).mp h⟩

theorem isOpen_inner : IsOpen s.inner := s.inner_eq.symm ▸ isOpen_interior

theorem chart_mem_frontier (x : Solid) :
    s.chart x ∈ frontier (range s.chart) ↔ dist x.2 Standard.center = 1 := by
  rw [frontier,(isCompact_range s.chart.continuous).isClosed.closure_eq,mem_sdiff,
    s.chart_mem_interior,not_lt]
  have h : dist x.2 Standard.center ≤ 1 := x.2.property
  exact ⟨fun h' => le_antisymm h h'.2,fun h' => ⟨⟨x,rfl⟩,h'.ge⟩⟩

theorem frontier_eq :
    frontier (range s.chart) = s.chart '' {x | dist x.2 Standard.center = 1} := by
  ext p
  constructor
  · intro h
    have hr : p ∈ range s.chart :=
      (isCompact_range s.chart.continuous).isClosed.frontier_subset h
    obtain ⟨x,rfl⟩ := hr
    exact ⟨x,(s.chart_mem_frontier x).mp h,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact (s.chart_mem_frontier x).mpr hx

end Stage

namespace Tube
variable (P : Tube)

theorem insert_mem_interior {r : ℕ} (hr : 0 < r) (θ : Framing) (a b : Scale) (x : Solid) :
    P.insert r θ a b x ∈ interior (range (P.insert r θ a b)) ↔
      dist x.2 Standard.center < 1 :=
  relative_mem_interior (P.insert_emb hr θ a b) (P.insert_inside r θ a b) x

theorem original_mem_interior (inside : ∀ p, dist (P.original p).2 Standard.center < 1)
    (x : Solid) :
    P.original x ∈ interior (range P.original) ↔ dist x.2 Standard.center < 1 :=
  relative_mem_interior P.emb inside x

theorem lift_mem_interior (inside : ∀ p, dist (P.original p).2 Standard.center < 1)
    {r : ℕ} (hr : 0 < r) (x : Solid) :
    P.lift r x ∈ interior (range (P.lift r)) ↔ dist x.2 Standard.center < 1 :=
  (P.lift_interior_iff hr x).trans (P.original_mem_interior inside _)

end Tube
end
end WildKnot.TubeLift

namespace WildKnot.Clasp
open TubeLift Set

theorem tube_strict (p : Solid) : dist (tube.original p).2 Standard.center < 1 := by
  rw [Subtype.dist_eq]
  change dist (tube.original p).2.val (0 : ℂ) < 1
  rw [dist_zero_right]
  exact (inside p).trans_lt (by norm_num)

theorem tube_mem_interior (x : Solid) :
    tube.original x ∈ interior (range tube.original) ↔ dist x.2 Standard.center < 1 :=
  tube.original_mem_interior tube_strict x

theorem lift_mem_interior {r : ℕ} (hr : 0 < r) (x : Solid) :
    tube.lift r x ∈ interior (range (tube.lift r)) ↔ dist x.2 Standard.center < 1 :=
  tube.lift_mem_interior tube_strict hr x

end WildKnot.Clasp
