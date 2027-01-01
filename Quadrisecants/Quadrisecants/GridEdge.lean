import Quadrisecants.LiftedSplitGrid
import Mathlib.Tactic.Abel

/-!
# Lower-dimensional boundaries in the oriented cubic grid

An edge is named by its direction and its initial vertex. All three
degrees use the convention that the lower endpoint has positive sign.
A face normal to the first axis in a cyclic order has the two remaining
axes as its ordered coordinates.
-/

namespace Quadrisecants.LiftedSplit.Grid
open Axis Finsupp
noncomputable section

abbrev Edge := Axis × Cube

def Axis.next : Axis → Axis
  | x => y
  | y => z
  | z => x

def Axis.prev : Axis → Axis
  | x => z
  | y => x
  | z => y

def tip : Edge → Cube
  | (x,i,j,k) => (i+1,j,k)
  | (y,i,j,k) => (i,j+1,k)
  | (z,i,j,k) => (i,j,k+1)

@[simp] theorem below_tip (a : Axis) (p : Cube) : below (a,tip (a,p)) = p := by
  obtain ⟨i,j,k⟩ := p
  cases a <;> simp [tip,below]

@[simp] theorem tip_below (a : Axis) (p : Cube) : tip (a,below (a,p)) = p := by
  obtain ⟨i,j,k⟩ := p
  cases a <;> simp [tip,below]

theorem below_eq_iff (a : Axis) (p q : Cube) : below (a,p) = q ↔ p = tip (a,q) :=
  ⟨fun h => by rw [← h,tip_below],fun h => by rw [h,below_tip]⟩

theorem eq_below_iff (a : Axis) (p q : Cube) : q = below (a,p) ↔ tip (a,q) = p :=
  ⟨fun h => by rw [h,tip_below],fun h => by rw [← h,below_tip]⟩

theorem tip_comm (a b : Axis) (p : Cube) : tip (a,tip (b,p)) = tip (b,tip (a,p)) := by
  cases a <;> cases b <;> rfl

variable {M : Type*} [AddCommGroup M] (R : Type*) [Ring R] [Module R M]

def edgeBoundaryOver : (Edge →₀ M) →ₗ[R] Cube →₀ M :=
  lmapDomain M R Prod.snd - lmapDomain M R tip

def faceBoundaryOver : (Face →₀ M) →ₗ[R] Edge →₀ M :=
  (lmapDomain M R (fun f => (f.1.prev,f.2)) -
    lmapDomain M R (fun f => (f.1.prev,tip (f.1.next,f.2)))) -
  (lmapDomain M R (fun f => (f.1.next,f.2)) -
    lmapDomain M R (fun f => (f.1.next,tip (f.1.prev,f.2))))

abbrev edgeBoundary := edgeBoundaryOver (M := ℤ) ℤ
abbrev faceBoundary := faceBoundaryOver (M := ℤ) ℤ

theorem edgeBoundaryOver_single (e : Edge) (c : M) :
    edgeBoundaryOver R (single e c) = single e.2 c - single (tip e) c := by
  simp only [edgeBoundaryOver, LinearMap.sub_apply, lmapDomain_apply, mapDomain_single]

theorem faceBoundaryOver_single (a : Axis) (p : Cube) (c : M) :
    faceBoundaryOver R (single (a,p) c) =
      (single (a.prev,p) c - single (a.prev,tip (a.next,p)) c) -
      (single (a.next,p) c - single (a.next,tip (a.prev,p)) c) := by
  simp only [faceBoundaryOver, LinearMap.sub_apply, lmapDomain_apply, mapDomain_single]

theorem edgeBoundary_single (e : Edge) (c : ℤ) :
    edgeBoundary (single e c) = single e.2 c - single (tip e) c :=
  edgeBoundaryOver_single ℤ e c

theorem faceBoundary_single (a : Axis) (p : Cube) (c : ℤ) :
    faceBoundary (single (a,p) c) =
      (single (a.prev,p) c - single (a.prev,tip (a.next,p)) c) -
      (single (a.next,p) c - single (a.next,tip (a.prev,p)) c) :=
  faceBoundaryOver_single ℤ a p c

theorem edgeBoundaryOver_apply (w : Edge →₀ M) (p : Cube) :
    edgeBoundaryOver R w p = (w (x,p) - w (x,below (x,p))) +
      (w (y,p) - w (y,below (y,p))) + (w (z,p) - w (z,below (z,p))) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add,Finsupp.add_apply,hu,hv]
    simp only [Finsupp.add_apply]
    abel
  | single e c =>
    obtain ⟨a,q⟩ := e
    rw [edgeBoundaryOver_single]
    cases a <;> simp [Finsupp.single_apply,eq_below_iff,below_eq_iff]

theorem faceBoundaryOver_apply (w : Face →₀ M) (a : Axis) (p : Cube) :
    faceBoundaryOver R w (a,p) =
      (w (a.next,p) - w (a.next,below (a.prev,p))) -
      (w (a.prev,p) - w (a.prev,below (a.next,p))) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add,Finsupp.add_apply,hu,hv]
    simp only [Finsupp.add_apply]
    abel
  | single f c =>
    obtain ⟨b,q⟩ := f
    rw [faceBoundaryOver_single]
    cases a <;> cases b <;> simp [Finsupp.single_apply,eq_below_iff,below_eq_iff,
      Axis.next, Axis.prev]

theorem edgeBoundary_faceBoundary_over (w : Face →₀ M) :
    edgeBoundaryOver R (faceBoundaryOver R w) = 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,hu,hv,add_zero]
  | single f c =>
    obtain ⟨a,p⟩ := f
    simp only [faceBoundaryOver_single,map_sub,edgeBoundaryOver_single,
      tip_comm a.prev a.next p]
    abel

theorem faceBoundary_boundary_over (w : Cube →₀ M) :
    faceBoundaryOver R (boundaryOver R w) = 0 := by
  apply Finsupp.ext
  rintro ⟨a,i,j,k⟩
  rw [faceBoundaryOver_apply]
  have eval (f : Face) : boundaryOver R w f = w f.2 - w (below f) := rfl
  cases a <;> simp only [eval,Axis.next,Axis.prev,below,Finsupp.zero_apply] <;> abel

theorem faceBoundaryOver_eq_zero_iff (w : Face →₀ M) :
    faceBoundaryOver R w = 0 ↔ Closed w := by
  constructor
  · intro h
    have eq (a : Axis) (p : Cube) := sub_eq_zero.mp
      ((faceBoundaryOver_apply R w a p).symm.trans (DFunLike.congr_fun h (a,p)))
    exact ⟨fun i j k => eq z (i,j,k),fun i j k => (eq y (i,j,k)).symm⟩
  · intro h
    obtain ⟨u,rfl⟩ := fill_over R h
    exact faceBoundary_boundary_over R u

theorem edgeBoundary_apply (w : Edge →₀ ℤ) (p : Cube) :
    edgeBoundary w p = (w (x,p) - w (x,below (x,p))) +
      (w (y,p) - w (y,below (y,p))) + (w (z,p) - w (z,below (z,p))) :=
  edgeBoundaryOver_apply ℤ w p

theorem faceBoundary_apply (w : Face →₀ ℤ) (a : Axis) (p : Cube) :
    faceBoundary w (a,p) =
      (w (a.next,p) - w (a.next,below (a.prev,p))) -
      (w (a.prev,p) - w (a.prev,below (a.next,p))) :=
  faceBoundaryOver_apply ℤ w a p

theorem edgeBoundary_faceBoundary (w : Face →₀ ℤ) :
    edgeBoundary (faceBoundary w) = 0 := edgeBoundary_faceBoundary_over ℤ w

theorem faceBoundary_boundary (w : Cube →₀ ℤ) :
    faceBoundary (boundaryOver ℤ w) = 0 := faceBoundary_boundary_over ℤ w

theorem faceBoundary_eq_zero_iff (w : Face →₀ ℤ) :
    faceBoundary w = 0 ↔ Closed w := faceBoundaryOver_eq_zero_iff ℤ w

end
end Quadrisecants.LiftedSplit.Grid
