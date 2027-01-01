import Quadrisecants.Triangle
import Quadrisecants.Steps

/-!
# Incidence of edges between and along rows

All transverse edges between the rails occur twice. An interval on a
row occurs once in each neighboring strip, including when the two rows
have unequal sizes.
-/
namespace Quadrisecants.Zipper

open Set

variable {w : ℕ → ℕ} (Z : Rows w) {i j : ℕ}

theorem rung_iff (hj : j ≤ w i + w (i+1)) (q : Face w) :
    rung Z i j ⊆ face Z q ↔
      i = q.val.1 ∧ (j = q.val.2 ∨ j = q.val.2 + 1) := by
  rw [classify Z q (rung_card Z i j),rung_eq Z hj q.property.le,
    rung_eq Z hj q.property]
  simp only [Ne.symm (wall_ne_rung Z),false_and,or_false,← and_or_left]

theorem face_injective : Function.Injective (face Z) := by
  intro p q e
  have h := (rung_iff Z p.property.le q).mp (e ▸ subset_union_left)
  have h' := (rung_iff Z q.property.le p).mp (e.symm ▸ subset_union_left)
  exact Subtype.ext (Prod.ext h.1 (by omega))

theorem rung_two (hj : j < w i + w (i+1)) (hp : 0 < j) :
    ∃ f g, f ≠ g ∧ ∀ q, rung Z i j ⊆ face Z q ↔ q = f ∨ q = g := by
  refine ⟨⟨(i,j),hj⟩,⟨(i,j-1),show j-1 < w i + w (i+1) by omega⟩,?_,?_⟩
  · simp only [ne_eq, Subtype.mk.injEq, Prod.mk.injEq]
    omega
  · rintro ⟨⟨k,l⟩,hl⟩
    rw [rung_iff Z hj.le]
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    omega

def Left (i j : ℕ) (q : Face w) : Prop :=
  i = q.val.1 ∧ (Z i).a q.val.2 = j ∧ (Z i).a (q.val.2+1) = j+1

def Right (i j : ℕ) (q : Face w) : Prop :=
  i = q.val.1+1 ∧ (Z q.val.1).b q.val.2 = j ∧ (Z q.val.1).b (q.val.2+1) = j+1

theorem wall_iff (i j : ℕ) (q : Face w) :
    wall i j ⊆ face Z q ↔ Left Z i j q ∨ Right Z i j q := by
  rw [classify Z q (wall_card i j)]
  simp only [wall_ne_rung, false_or, wall_eq,Left,Right]
  apply or_congr
  · constructor
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨rfl,rfl,h⟩
    · rintro ⟨rfl,rfl,h⟩
      exact ⟨⟨rfl,rfl⟩,h⟩
  · constructor
    · rintro ⟨⟨rfl,rfl⟩,h⟩
      exact ⟨rfl,rfl,h⟩
    · rintro ⟨rfl,rfl,h⟩
      exact ⟨⟨rfl,rfl⟩,h⟩

theorem wall_bound {q : Face w} (h : wall i j ⊆ face Z q) : j < w i := by
  rcases (wall_iff Z i j q).mp h with ⟨rfl,_,eq⟩ | ⟨rfl,_,eq⟩
  · have := ((Z q.val.1).bound (q.val.2+1) q.property).1
    omega
  · have := ((Z q.val.1).bound (q.val.2+1) q.property).2
    omega

theorem left_once (hj : j < w i) : ∃! q, Left Z i j q := by
  obtain ⟨l,⟨hl,h₁,h₂⟩,hu⟩ := (Z i).left_unique j hj
  refine ⟨⟨(i,l),hl⟩,⟨rfl,h₁,h₂⟩,?_⟩
  rintro ⟨⟨x,y⟩,hy⟩ ⟨(h : i = x),h₃,h₄⟩
  subst x
  exact Subtype.ext (Prod.ext rfl (hu y ⟨hy,h₃,h₄⟩))

theorem right_once (hj : j < w (i+1)) : ∃! q, Right Z (i+1) j q := by
  obtain ⟨l,⟨hl,h₁,h₂⟩,hu⟩ := (Z i).right_unique j hj
  refine ⟨⟨(i,l),hl⟩,⟨rfl,h₁,h₂⟩,?_⟩
  rintro ⟨⟨x,y⟩,hy⟩ ⟨(h : i+1 = x+1),h₃,h₄⟩
  have : i = x := Nat.succ.inj h
  subst x
  exact Subtype.ext (Prod.ext rfl (hu y ⟨hy,h₃,h₄⟩))

theorem wall_one (hj : j < w 0) : ∃! q, wall 0 j ⊆ face Z q := by
  obtain ⟨p,hp,hu⟩ := left_once Z hj
  refine ⟨p,(wall_iff Z _ _ p).mpr (.inl hp),fun q hq => ?_⟩
  rcases (wall_iff Z _ _ q).mp hq with h|h
  · exact hu q h
  · exact (Nat.succ_ne_zero _ h.1.symm).elim

theorem wall_two (hj : j < w (i+1)) :
    ∃ f g, f ≠ g ∧ ∀ q, wall (i+1) j ⊆ face Z q ↔ q = f ∨ q = g := by
  obtain ⟨p,hp,hu⟩ := left_once Z hj
  obtain ⟨q,hq,hv⟩ := right_once Z hj
  refine ⟨p,q,?_,fun r => ?_⟩
  · intro eq
    subst p
    exact Nat.ne_of_lt (Nat.lt_succ_self _) (hp.1.symm.trans hq.1)
  · rw [wall_iff]
    constructor
    · exact Or.imp (hu r) (hv r)
    · rintro (rfl|rfl)
      · exact .inl hp
      · exact .inr hq

end Quadrisecants.Zipper
