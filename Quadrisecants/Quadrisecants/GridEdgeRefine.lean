import Quadrisecants.GridEdge
import Quadrisecants.GridRefine

/-!
# Dyadic refinement in dimensions one and zero

An oriented edge splits into two consecutive oriented edges. A refined
edge occurs in an old grid line precisely when the two transverse
coordinates lie on external faces. This criterion expresses cancellation
of the interior edges of a subdivided square.
-/

namespace Quadrisecants.LiftedSplit.Grid
open Finsupp
open scoped Classical
noncomputable section

def refineVertex : (Cube →₀ ℤ) →ₗ[ℤ] Cube →₀ ℤ :=
  lmapDomain ℤ ℤ corner

def refineEdge : (Edge →₀ ℤ) →ₗ[ℤ] Edge →₀ ℤ :=
  lmapDomain ℤ ℤ (fun e => (e.1,corner e.2)) +
    lmapDomain ℤ ℤ (fun e => (e.1,tip (e.1,corner e.2)))

theorem refineVertex_single (p : Cube) (c : ℤ) :
    refineVertex (single p c) = single (corner p) c := by
  rw [refineVertex,lmapDomain_apply,mapDomain_single]

theorem refineEdge_single (a : Axis) (p : Cube) (c : ℤ) :
    refineEdge (single (a,p) c) =
      single (a,corner p) c + single (a,tip (a,corner p)) c := by
  simp only [refineEdge,LinearMap.add_apply,lmapDomain_apply,mapDomain_single]

theorem tip_tip_corner (a : Axis) (p : Cube) :
    tip (a,tip (a,corner p)) = corner (tip (a,p)) := by
  obtain ⟨i,j,k⟩ := p
  cases a <;> simp [tip,corner] <;> omega

theorem edgeBoundary_refineEdge (w : Edge →₀ ℤ) :
    edgeBoundary (refineEdge w) = refineVertex (edgeBoundary w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,map_add]
  | single e c =>
    obtain ⟨a,p⟩ := e
    simp only [refineEdge_single,map_add,edgeBoundary_single,map_sub,
      refineVertex_single,tip_tip_corner]
    abel

def externalEdge (e : Edge) : Prop :=
  external (e.1.next,e.2) ∧ external (e.1.prev,e.2)

theorem corner_iff (a : Axis) (p q : Cube) :
    corner p = q ↔ p = parent q ∧ externalEdge (a,q) ∧ external (a,q) := by
  obtain ⟨i,j,k⟩ := p
  obtain ⟨l,m,n⟩ := q
  cases a <;> simp [externalEdge,external,Axis.next,Axis.prev,
    corner,parent,coarse,below] <;> omega

theorem tip_corner_iff (a : Axis) (p q : Cube) :
    tip (a,corner p) = q ↔ p = parent q ∧ externalEdge (a,q) ∧ ¬ external (a,q) := by
  obtain ⟨i,j,k⟩ := p
  obtain ⟨l,m,n⟩ := q
  cases a <;> simp [externalEdge,external,Axis.next,Axis.prev,
    tip,corner,parent,coarse,below] <;> omega

theorem refineEdge_apply (w : Edge →₀ ℤ) (e : Edge) :
    refineEdge w e = if externalEdge e then w (coarse e) else 0 := by
  obtain ⟨a,p⟩ := e
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add,Finsupp.add_apply,hu,hv,Finsupp.add_apply]
    split <;> simp
  | single e c =>
    obtain ⟨b,q⟩ := e
    rw [refineEdge_single]
    by_cases h : b = a
    · subst b
      by_cases he : externalEdge (a,p) <;> by_cases ha : external (a,p) <;>
        simp [Finsupp.single_apply,coarse,corner_iff a,tip_corner_iff,he,ha]
    · simp [coarse,h]

theorem refineVertex_corner (w : Cube →₀ ℤ) (p : Cube) :
    refineVertex w (corner p) = w p := by
  have h : Function.LeftInverse parent corner := parent_corner
  exact Finsupp.mapDomain_apply_of_injective h.injective w p

theorem refineVertex_apply (w : Cube →₀ ℤ) (p : Cube) :
    refineVertex w p = if corner (parent p) = p then w (parent p) else 0 := by
  split
  · rename_i h
    exact (congrArg (refineVertex w) h.symm).trans (refineVertex_corner w (parent p))
  · rename_i h
    by_contra hn
    obtain ⟨q,rfl⟩ := Finsupp.mem_range_of_mapDomain_ne_zero (f := corner) (x := w) hn
    exact h (by rw [parent_corner])

theorem refineVertex_injective : Function.Injective refineVertex := by
  intro u v e
  apply Finsupp.ext
  intro p
  rw [← refineVertex_corner u, e, refineVertex_corner]

theorem refineEdge_corner (w : Edge →₀ ℤ) (a : Axis) (p : Cube) :
    refineEdge w (a,corner p) = w (a,p) := by
  rw [refineEdge_apply,ite_eq_left ((corner_iff a p _).mp rfl).2.1,coarse,parent_corner]

theorem refineEdge_injective : Function.Injective refineEdge := by
  intro u v e
  apply Finsupp.ext
  rintro ⟨a,p⟩
  rw [← refineEdge_corner u, e, refineEdge_corner]

theorem external_below {a b : Axis} (h : a ≠ b) (p : Cube) :
    external (a,below (b,p)) ↔ external (a,p) := by
  obtain ⟨i,j,k⟩ := p
  cases a <;> cases b <;> simp_all [external,coarse,parent,below]

theorem refineFace_diff (v : Face →₀ ℤ) {a b : Axis} (hne : a ≠ b) (p : Cube) :
    refineFace v (a,p) - refineFace v (a,below (b,p)) =
      if external (a,p) ∧ external (b,p) then
        v (a,parent p) - v (a,below (b,parent p)) else 0 := by
  rw [refineFace_apply,refineFace_apply]
  by_cases ha : external (a,p)
  · rw [ite_eq_left ha,ite_eq_left ((external_below hne p).mpr ha)]
    by_cases hb : external (b,p)
    · have eq : parent (below (b,p)) = below (b,parent p) := hb
      rw [ite_eq_left ⟨ha,hb⟩]
      simp only [coarse,eq]
    · rw [ite_eq_right (fun h => hb h.2)]
      simp only [coarse,internal hb,sub_self]
  · rw [ite_eq_right ha,ite_eq_right (mt (external_below hne p).mp ha),
      ite_eq_right (fun h => ha h.1),sub_self]

theorem faceBoundary_refineFace (v : Face →₀ ℤ) :
    faceBoundary (refineFace v) = refineEdge (faceBoundary v) := by
  apply Finsupp.ext
  rintro ⟨a,p⟩
  have ne : a.next ≠ a.prev := by cases a <;> decide
  rw [faceBoundary_apply,refineFace_diff v ne,refineFace_diff v ne.symm,
    refineEdge_apply]
  simp only [externalEdge,coarse,faceBoundary_apply,and_comm]
  split <;> simp

end
end Quadrisecants.LiftedSplit.Grid
