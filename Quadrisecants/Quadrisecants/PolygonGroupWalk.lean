import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The polygonal path groupoid

A walk is a finite composite of oriented straight edges. The relations
allow a constant step or a backtrack to be removed and an intermediate
vertex to be suppressed when the entire triangle lies in the space.
All relations can also be used backwards and inside longer walks.
-/

namespace Quadrisecants.PolygonGroup
open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

def Edge (x y : U) : Prop := segment ℝ x.val y.val ⊆ U

def Triangle (x y z : U) : Prop := convexHull ℝ {x.val, y.val, z.val} ⊆ U

variable {w x y z : U}

theorem Edge.refl (x : U) : Edge x x := by
  rw [Edge, segment_same]
  exact singleton_subset_iff.mpr x.property

theorem Edge.symm (h : Edge x y) : Edge y x := by
  rw [Edge, segment_symm]
  exact h

theorem Edge.of_convex {V : Set E} (cv : Convex ℝ V) (sub : V ⊆ U)
    (hx : x.val ∈ V) (hy : y.val ∈ V) : Edge x y := (cv.segment_subset hx hy).trans sub

theorem Triangle.of_convex {V : Set E} (cv : Convex ℝ V) (sub : V ⊆ U)
    (hx : x.val ∈ V) (hy : y.val ∈ V) (hz : z.val ∈ V) : Triangle x y z := by
  apply Subset.trans _ sub
  exact convexHull_min (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) cv

inductive Walk : U → U → Type _
  | nil (x : U) : Walk x x
  | edge {x y : U} (h : Edge x y) : Walk x y
  | trans {x y z : U} (p : Walk x y) (q : Walk y z) : Walk x z

inductive Moves : {x y : U} → Walk x y → Walk x y → Prop
  | refl {x y : U} (p : Walk x y) : Moves p p
  | symm {x y : U} {p q : Walk x y} : Moves p q → Moves q p
  | trans {x y : U} {p q r : Walk x y} : Moves p q → Moves q r → Moves p r
  | join {x y z : U} {p p' : Walk x y} {q q' : Walk y z} :
      Moves p p' → Moves q q' → Moves (p.trans q) (p'.trans q')
  | nil_trans {x y : U} (p : Walk x y) : Moves ((Walk.nil x).trans p) p
  | trans_nil {x y : U} (p : Walk x y) : Moves (p.trans (.nil y)) p
  | assoc {w x y z : U} (p : Walk w x) (q : Walk x y) (r : Walk y z) :
      Moves ((p.trans q).trans r) (p.trans (q.trans r))
  | stationary (x : U) : Moves (.edge (.refl x)) (.nil x)
  | backtrack {x y : U} (h : Edge x y) : Moves ((Walk.edge h).trans (.edge h.symm)) (.nil x)
  | triangle {x y z : U} (h : Edge x y) (k : Edge y z) (l : Edge x z) (t : Triangle x y z) :
      Moves ((Walk.edge h).trans (.edge k)) (.edge l)

def setoid (x y : U) : Setoid (Walk x y) where
  r := Moves
  iseqv := ⟨Moves.refl, Moves.symm, Moves.trans⟩

def Class (x y : U) := Quotient (setoid x y)

namespace Class

def mk (p : Walk x y) : Class x y := Quotient.mk (setoid x y) p

theorem eq {p q : Walk x y} : mk p = mk q ↔ Moves p q := Quotient.eq

@[elab_as_elim] theorem induction {P : Class x y → Prop} (p : Class x y)
    (step : ∀ w, P (mk w)) : P p := Quotient.inductionOn p step

def nil (x : U) : Class x x := mk (.nil x)

def edge (h : Edge x y) : Class x y := mk (.edge h)

def trans (p : Class x y) (q : Class y z) : Class x z :=
  Quotient.liftOn₂ p q (fun p q => mk (p.trans q))
    (fun _ _ _ _ e f => eq.mpr (Moves.join e f))

@[simp] theorem mk_trans (p : Walk x y) (q : Walk y z) :
    mk (p.trans q) = (mk p).trans (mk q) := rfl

@[simp] theorem nil_trans (p : Class x y) : (nil x).trans p = p := by
  induction p using induction with
  | step w => exact eq.mpr (.nil_trans w)

@[simp] theorem trans_nil (p : Class x y) : p.trans (nil y) = p := by
  induction p using induction with
  | step w => exact eq.mpr (.trans_nil w)

theorem assoc (p : Class w x) (q : Class x y) (r : Class y z) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction p using induction with | step a =>
  induction q using induction with | step b =>
  induction r using induction with | step c =>
  exact eq.mpr (.assoc a b c)

theorem stationary (x : U) : edge (.refl x) = nil x := eq.mpr (.stationary x)

theorem backtrack (h : Edge x y) : (edge h).trans (edge h.symm) = nil x :=
  eq.mpr (.backtrack h)

theorem triangle (h : Edge x y) (k : Edge y z) (l : Edge x z) (t : Triangle x y z) :
    (edge h).trans (edge k) = edge l := eq.mpr (.triangle h k l t)

theorem exists_reverse (p : Class x y) :
    ∃ q : Class y x, p.trans q = nil x ∧ q.trans p = nil y := by
  induction p using induction with | step w =>
  induction w with
  | nil x => exact ⟨nil x, nil_trans _, nil_trans _⟩
  | edge h => exact ⟨edge h.symm, backtrack h, backtrack h.symm⟩
  | trans a b ha hb =>
    obtain ⟨r, hr, hr'⟩ := ha
    obtain ⟨s, hs, hs'⟩ := hb
    refine ⟨s.trans r, ?_, ?_⟩
    · rw [mk_trans, assoc, ← assoc (mk b), hs, nil_trans, hr]
    · rw [mk_trans, assoc, ← assoc r, hr', nil_trans, hs']

def reverse (p : Class x y) : Class y x := p.exists_reverse.choose

@[simp] theorem trans_reverse (p : Class x y) : p.trans p.reverse = nil x :=
  p.exists_reverse.choose_spec.1

@[simp] theorem reverse_trans (p : Class x y) : p.reverse.trans p = nil y :=
  p.exists_reverse.choose_spec.2

theorem cancel_left (p : Class x y) {q r : Class y z} (h : p.trans q = p.trans r) : q = r := by
  simpa only [← assoc, reverse_trans, nil_trans] using congrArg (trans p.reverse) h

theorem cancel_right {p q : Class x y} (r : Class y z) (h : p.trans r = q.trans r) : p = q := by
  simpa only [assoc, trans_reverse, trans_nil] using congrArg (fun t => trans t r.reverse) h

/-- The multiplication order agrees with Lean's fundamental group. -/
instance (x : U) : Group (Class x x) where
  one := nil x
  mul p q := q.trans p
  inv := reverse
  mul_assoc p q r := (assoc r q p).symm
  one_mul p := trans_nil p
  mul_one p := nil_trans p
  inv_mul_cancel p := trans_reverse p

end Class
end
end Quadrisecants.PolygonGroup
