import Quadrisecants.PolygonGroupChain
import Quadrisecants.PolygonGroupMap
import Quadrisecants.PolygonGroupBased

/-!
# Polygonal walks as chains modulo triangle boundaries

Open walks give classes in the quotient of all chains. For a loop
the chain is also a cycle, yielding a class in the homology group.
-/

namespace Quadrisecants.PolygonGroup
open Set Finsupp
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U V : Set E}
  {x y z : U}

abbrev Relative (U : Set E) := Chain E ⧸ boundaries U

def reduce (U : Set E) : Chain E →+ Relative U := QuotientAddGroup.mk' _

theorem reduce_zero (c : Chain E) : reduce U c = 0 ↔ c ∈ boundaries U :=
  QuotientAddGroup.eq_zero_iff c

theorem reduce_eq (c d : Chain E) : reduce U c = reduce U d ↔ c - d ∈ boundaries U := by
  rw [← sub_eq_zero, ← map_sub, reduce_zero]

theorem reduce_triangle (t : Triangle x y z) :
    reduce U (single (x.val,y.val) 1) + reduce U (single (y.val,z.val) 1) =
      reduce U (single (x.val,z.val) 1) := by
  rw [← map_add, reduce_eq]
  exact face_mem t

theorem reduce_constant (x : U) : reduce U (single (x.val,x.val) 1) = 0 := by
  have h : Triangle x x x := Triangle.of_convex (convex_singleton x.val)
    (singleton_subset_iff.mpr x.property) rfl rfl rfl
  exact add_left_cancel ((reduce_triangle h).trans (add_zero _).symm)

theorem Moves.reduce_eq {p q : Walk x y} (h : Moves p q) :
    reduce U p.chain = reduce U q.chain := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h k => exact h.trans k
  | join _ _ h k => rw [Walk.chain, Walk.chain, map_add, map_add, h, k]
  | nil_trans p => rw [Walk.chain, Walk.chain, zero_add]
  | trans_nil p => rw [Walk.chain, Walk.chain, add_zero]
  | assoc p q r => simp only [Walk.chain, add_assoc]
  | stationary x => rw [Walk.chain, Walk.chain, map_zero, reduce_constant x]
  | @backtrack x y h =>
    have t : Triangle x y x := Triangle.of_convex (convex_segment x.val y.val) h
      (left_mem_segment ..) (right_mem_segment ..) (left_mem_segment ..)
    simp only [Walk.chain, map_add, reduce_triangle t, reduce_constant x, map_zero]
  | triangle _ _ _ t => simp only [Walk.chain, map_add, reduce_triangle t]

theorem Walk.chain_map (i : U ⊆ V) (p : Walk x y) : (p.map i).chain = p.chain := by
  induction p with
  | nil => rfl
  | edge => rfl
  | trans p q hp hq => exact congrArg₂ (· + ·) hp hq

namespace Class

def weight (p : Class x y) : Relative U :=
  Quotient.liftOn p (fun w => reduce U w.chain) (fun _ _ h => Moves.reduce_eq h)

@[simp] theorem weight_mk (w : Walk x y) : (mk w).weight = reduce U w.chain := rfl

@[simp] theorem weight_nil (x : U) : (nil x).weight = 0 := map_zero (reduce U)

@[simp] theorem weight_edge (h : Edge x y) :
    (edge h).weight = reduce U (single (x.val,y.val) 1) := rfl

@[simp] theorem weight_trans (p : Class x y) (q : Class y z) :
    (p.trans q).weight = p.weight + q.weight := by
  induction p using Class.induction with | step p =>
  induction q using Class.induction with | step q =>
  exact map_add (reduce U) p.chain q.chain

@[simp] theorem weight_reverse (p : Class x y) : p.reverse.weight = -p.weight := by
  apply eq_neg_of_add_eq_zero_left
  rw [← weight_trans, reverse_trans, weight_nil]

def homology (p : Class x x) : (model E).groups.H U :=
  Quotient.liftOn p (fun w => (model E).mk U (Walk.cycle w))
    (fun p q h => ((model E).mk_eq_iff p.cycle q.cycle).mpr
      ((reduce_eq _ _).mp (Moves.reduce_eq h)))

theorem homology_mk (w : Walk x x) : (mk w).homology = (model E).mk U w.cycle := rfl

theorem homology_eq (p : Class x x) (c : cycles U) :
    p.homology = (model E).mk U c ↔ p.weight = reduce U c.val := by
  induction p using Class.induction with | step p =>
  exact ((model E).mk_eq_iff (U := U) p.cycle c).trans
    (reduce_eq (U := U) p.chain c.val).symm

theorem homology_zero (p : Class x x) : p.homology = 0 ↔ p.weight = 0 := by
  have h := p.homology_eq (0 : cycles U)
  change p.homology = (model E).mk U 0 ↔ p.weight = reduce U 0 at h
  rwa [map_zero, map_zero] at h

theorem homology_trans (p q : Class x x) :
    (p.trans q).homology = p.homology + q.homology := by
  induction p using Class.induction with | step p =>
  induction q using Class.induction with | step q =>
  exact map_add ((model E).mk U) p.cycle q.cycle

theorem homology_map (i : U ⊆ V) (p : Class x x) :
    (p.map i).homology = (model E).groups.map i p.homology := by
  induction p using Class.induction with | step p =>
  refine Eq.trans ?_ ((model E).map_mk i p.cycle).symm
  exact congrArg ((model E).mk V) (Subtype.ext (p.chain_map i))

end Class
end
end Quadrisecants.PolygonGroup
