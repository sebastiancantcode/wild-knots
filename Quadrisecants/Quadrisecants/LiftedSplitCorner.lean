import Quadrisecants.LiftedSplitModel
import Mathlib.GroupTheory.Congruence.Hom

/-!
# Comparing short walks inside one cube

The chosen walk between two vertices changes x, y, z in that order.
In the quotient by square moves its value is a difference of potentials
computed from the lower corner. Thus it is compatible with refinement.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Axis
noncomputable section

def relation (U : Set Face) : Con Word where
  r := Moves U
  iseqv := ⟨Moves.refl, Moves.symm, Moves.trans⟩
  mul' := Moves.mul

abbrev Q (U : Set Face) := (relation U).Quotient
def project (U : Set Face) : Word →* Q U := (relation U).mk'

theorem project_eq {U : Set Face} {v w : Word} :
    project U v = project U w ↔ Moves U v w := (relation U).eq

def leg (a : Axis) (p q : Cube) : Word :=
  if p = q then 1 else if tip (a,p) = q then FreeGroup.of (a,p) else (FreeGroup.of (a,q))⁻¹

def walk (p q : Cube) : Word :=
  leg x p (q.1,p.2) * leg y (q.1,p.2) (q.1,q.2.1,p.2.2) *
    leg z (q.1,q.2.1,p.2.2) q

@[simp] theorem walk_self (p : Cube) : walk p p = 1 := by simp [walk,leg]

def Vert (b p : Cube) : Prop :=
  (p.1 = b.1 ∨ p.1 = b.1 + 1) ∧ (p.2.1 = b.2.1 ∨ p.2.1 = b.2.1 + 1) ∧
    (p.2.2 = b.2.2 ∨ p.2.2 = b.2.2 + 1)

structure Box (U : Set Face) (b : Cube) : Prop where
  low : ∀ a, (a,b) ∈ U
  high : ∀ a, (a,tip (a,b)) ∈ U

variable {U : Set Face} {b : Cube}

theorem move_square {a : Axis} {p : Cube} (h : (a,p) ∈ U) :
    project U (FreeGroup.of (a.prev,p)) *
      project U (FreeGroup.of (a.next,tip (a.prev,p))) =
    project U (FreeGroup.of (a.next,p)) *
      project U (FreeGroup.of (a.prev,tip (a.next,p))) := by
  rw [← map_mul, ← map_mul]
  exact project_eq.mpr (Moves.square _ h)

theorem Box.positive (h : Box U b) (a : Axis) (p : Cube)
    (hp : Vert b p) (hq : Vert b (tip (a,p))) :
    project U (walk b p) * project U (FreeGroup.of (a,p)) =
      project U (walk b (tip (a,p))) := by
  obtain ⟨i,j,k⟩ := b
  obtain ⟨u,v,w⟩ := p
  have xy := move_square (h.low z)
  have xz := move_square (h.low y)
  have yz := move_square (h.low x)
  have xz' := move_square (h.high y)
  have yz' := move_square (h.high x)
  simp only [Axis.prev, Axis.next, tip] at xy xz yz xz' yz'
  cases a with
  | x =>
    simp only [Vert,tip] at hp hq
    have hu : u = i := by omega
    subst u
    rcases hp.2.1 with rfl|rfl <;> rcases hp.2.2 with rfl|rfl <;>
      simp [walk,leg,tip]
    · exact xz.symm
    · exact xy
    · rw [mul_assoc, ← xz', ← mul_assoc, xy]
  | y =>
    simp only [Vert,tip] at hp hq
    have hv : v = j := by omega
    subst v
    rcases hp.1 with rfl|rfl <;> rcases hp.2.2 with rfl|rfl <;>
      simp [walk,leg,tip]
    · exact yz
    · rw [mul_assoc, yz', mul_assoc]
  | z =>
    simp only [Vert,tip] at hp hq
    have hw : w = k := by omega
    subst w
    rcases hp.1 with rfl|rfl <;> rcases hp.2.1 with rfl|rfl <;>
      simp [walk,leg,tip]

theorem tip_ne (a : Axis) (p : Cube) : tip (a,p) ≠ p := by
  obtain ⟨i,j,k⟩ := p
  cases a <;> simp [tip]

theorem Box.leg_eq (h : Box U b) (a : Axis) (p q : Cube) (hp : Vert b p)
    (hq : Vert b q) (adj : p = q ∨ tip (a,p) = q ∨ tip (a,q) = p) :
    project U (walk b p) * project U (leg a p q) = project U (walk b q) := by
  rcases adj with rfl|rfl|rfl
  · simp [leg]
  · rw [leg, ite_eq_right (tip_ne a p).symm, ite_eq_left rfl]
    exact h.positive a p hp hq
  · have ne : tip (a,tip (a,q)) ≠ q := by
      obtain ⟨i,j,k⟩ := q
      cases a <;> simp [tip] <;> omega
    rw [leg, ite_eq_right (tip_ne a q), ite_eq_right ne, map_inv, ← h.positive a q hq hp,
      mul_inv_cancel_right]

theorem Box.walk_eq (h : Box U b) {p q : Cube} (hp : Vert b p) (hq : Vert b q) :
    project U (walk b p) * project U (walk p q) = project U (walk b q) := by
  have adj {s t l : ℤ} (hs : s = l ∨ s = l + 1) (ht : t = l ∨ t = l + 1) :
      s = t ∨ s+1 = t ∨ t+1 = s := by omega
  have h₁ : Vert b (q.1,p.2) := ⟨hq.1,hp.2⟩
  have h₂ : Vert b (q.1,q.2.1,p.2.2) := ⟨hq.1,hq.2.1,hp.2.2⟩
  have hx : p = (q.1,p.2) ∨ tip (x,p) = (q.1,p.2) ∨ tip (x,q.1,p.2) = p := by
    obtain ⟨i,j,k⟩ := p
    simpa [tip] using adj hp.1 hq.1
  have hy : (q.1,p.2) = (q.1,q.2.1,p.2.2) ∨ tip (y,q.1,p.2) = (q.1,q.2.1,p.2.2) ∨
      tip (y,q.1,q.2.1,p.2.2) = (q.1,p.2) := by
    obtain ⟨i,j,k⟩ := p
    simpa [tip] using adj hp.2.1 hq.2.1
  have hz : (q.1,q.2.1,p.2.2) = q ∨ tip (z,q.1,q.2.1,p.2.2) = q ∨
      tip (z,q) = (q.1,q.2.1,p.2.2) := by
    obtain ⟨i,j,k⟩ := q
    simpa [tip] using adj hp.2.2 hq.2.2
  conv_lhs => rhs; unfold walk
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, h.leg_eq x _ _ hp h₁ hx,
    h.leg_eq y _ _ h₁ h₂ hy, h.leg_eq z _ _ h₂ hq hz]

theorem Box.triangle (h : Box U b) {p q r : Cube}
    (hp : Vert b p) (hq : Vert b q) (hr : Vert b r) :
    project U (walk p q) * project U (walk q r) = project U (walk p r) := by
  apply mul_left_cancel (a := project U (walk b p))
  rw [← mul_assoc, h.walk_eq hp hq, h.walk_eq hq hr, h.walk_eq hp hr]

end
end Quadrisecants.LiftedSplit.Grid.Twist
