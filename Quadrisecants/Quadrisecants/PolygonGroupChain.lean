import Quadrisecants.PolygonGroupWalk
import Quadrisecants.MeshHomology
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel

/-!
# Integral polygonal chains

All ambient edges use the same index type. Their support is restricted
by requiring the full straight segments to lie in the indicated set.
Orientations agree with the cubical boundary, positive at the source.
-/

namespace Quadrisecants.PolygonGroup
open Set Finsupp
noncomputable section

abbrev Chain (E : Type*) := (E × E) →₀ ℤ

variable {E : Type*}

def boundary : Chain E →ₗ[ℤ] (E →₀ ℤ) :=
  lmapDomain ℤ ℤ Prod.fst - lmapDomain ℤ ℤ Prod.snd

theorem boundary_single (e : E × E) (c : ℤ) :
    boundary (single e c) = single e.1 c - single e.2 c := by
  simp only [boundary, LinearMap.sub_apply, lmapDomain_apply, mapDomain_single]

def face (x y z : E) : Chain E :=
  single (x,y) 1 + single (y,z) 1 - single (x,z) 1

@[simp] theorem boundary_face (x y z : E) : boundary (face x y z) = 0 := by
  simp only [face, map_add, map_sub, boundary_single]
  abel

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E} {c d : Chain E}

def Supported (U : Set E) (c : Chain E) : Prop :=
  ∀ e, c e ≠ 0 → segment ℝ e.1 e.2 ⊆ U

namespace Supported

theorem mono (h : Supported U c) (i : U ⊆ V) : Supported V c :=
  fun e he => (h e he).trans i

theorem zero (U : Set E) : Supported U 0 := fun _ h => (h rfl).elim

theorem single {x y : E} (h : segment ℝ x y ⊆ U) (n : ℤ) :
    Supported U (Finsupp.single (x,y) n) := by
  intro e he
  have eq : e = (x,y) := by
    by_contra hn
    exact he (Finsupp.single_eq_of_ne hn)
  subst e
  exact h

theorem add (hc : Supported U c) (hd : Supported U d) : Supported U (c + d) := by
  intro e he
  by_cases h : c e = 0
  · exact hd e (fun k => he (by rw [Finsupp.add_apply,h,k,add_zero]))
  · exact hc e h

theorem neg (hc : Supported U c) : Supported U (-c) :=
  fun e he => hc e (fun h => he (by rw [Finsupp.neg_apply, h, neg_zero]))

theorem sub (hc : Supported U c) (hd : Supported U d) : Supported U (c - d) := by
  rw [sub_eq_add_neg]
  exact hc.add hd.neg

end Supported

def cycles (U : Set E) : AddSubgroup (Chain E) where
  carrier := {c | Supported U c ∧ boundary c = 0}
  zero_mem' := ⟨Supported.zero U, map_zero _⟩
  add_mem' {c d} hc hd := ⟨hc.1.add hd.1, by rw [map_add, hc.2, hd.2, add_zero]⟩
  neg_mem' {c} h := ⟨h.1.neg, by rw [map_neg, h.2, neg_zero]⟩

def boundaries (U : Set E) : AddSubgroup (Chain E) :=
  AddSubgroup.closure {b | ∃ x y z, convexHull ℝ {x,y,z} ⊆ U ∧ face x y z = b}

theorem cycles_mono : Monotone (cycles (E := E)) :=
  fun _ _ i _ h => ⟨h.1.mono i, h.2⟩

theorem boundaries_mono : Monotone (boundaries (E := E)) := by
  intro U V i
  apply AddSubgroup.closure_mono
  rintro _ ⟨x,y,z,sub,rfl⟩
  exact ⟨x,y,z,sub.trans i,rfl⟩

theorem face_mem {x y z : E} (h : convexHull ℝ {x,y,z} ⊆ U) :
    face x y z ∈ boundaries U :=
  AddSubgroup.subset_closure ⟨x,y,z,h,rfl⟩

theorem boundaries_le_cycles (U : Set E) : boundaries U ≤ cycles U := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,y,z,h,rfl⟩
  have cv := convex_convexHull ℝ ({x,y,z} : Set E)
  have hx : x ∈ convexHull ℝ {x,y,z} := subset_convexHull ℝ _ (by simp)
  have hy : y ∈ convexHull ℝ {x,y,z} := subset_convexHull ℝ _ (by simp)
  have hz : z ∈ convexHull ℝ {x,y,z} := subset_convexHull ℝ _ (by simp)
  have a := Supported.single ((cv.segment_subset hx hy).trans h) 1
  have b := Supported.single ((cv.segment_subset hy hz).trans h) 1
  have c := Supported.single ((cv.segment_subset hx hz).trans h) 1
  exact ⟨(a.add b).sub c, boundary_face _ _ _⟩

def model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Mesh.Model E (Chain E) :=
  .ofData cycles boundaries cycles_mono boundaries_mono

namespace Walk
variable {x y : U}

def chain : {x y : U} → Walk x y → Chain E
  | _, _, .nil _ => 0
  | x, y, .edge _ => single (x.val, y.val) 1
  | _, _, .trans p q => p.chain + q.chain

theorem supported (p : Walk x y) : Supported U p.chain := by
  induction p with
  | nil => exact Supported.zero _
  | edge h => exact Supported.single h _
  | trans _ _ hp hq => exact hp.add hq

theorem boundary_chain (p : Walk x y) :
    boundary p.chain = single x.val 1 - single y.val 1 := by
  induction p with
  | nil => rw [chain, map_zero, sub_self]
  | edge => exact boundary_single _ _
  | trans p q hp hq => rw [chain, map_add, hp, hq, sub_add_sub_cancel]

def cycle (p : Walk x x) : cycles U :=
  ⟨p.chain, p.supported, by rw [p.boundary_chain, sub_self]⟩

end Walk
end
end Quadrisecants.PolygonGroup
