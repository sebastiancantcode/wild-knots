import Quadrisecants.Incidence
import Quadrisecants.Crossings

/-!
# A two-colored mesh with one entrance

The two long sides have opposite constant colors. The finite end
changes color just once. The colors in the interior are arbitrary.
-/
namespace Quadrisecants.Zipper

open Set Crossings
variable {w : ℕ → ℕ}

structure Rails (w : ℕ → ℕ) where
  col : Node → Bool
  bottom : ∀ i, col (i,0) = true
  top : ∀ i, col (i,w i) = false
  gate : ℕ
  bound : gate < w 0
  front : ∀ j, j ≤ w 0 → (col (0,j) = true ↔ j ≤ gate)

variable (Z : Rows w) (C : Rails w)

theorem mixed_pair {a b : Node} {c : Node → Bool} :
    Mixed c {a,b} ↔ c a ≠ c b := by
  refine ⟨?_,fun h => ⟨a,b,h,rfl⟩⟩
  rintro ⟨x,y,h,e⟩
  rcases pair_eq_pair_iff.mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact h.symm

theorem gate_iff {j : ℕ} (hj : j < w 0) :
    Mixed C.col (wall 0 j) ↔ j = C.gate := by
  rw [wall,mixed_pair]
  have h₀ := C.front j hj.le
  have h₁ := C.front (j+1) hj
  cases h : C.col (0,j) <;> cases h' : C.col (0,j+1) <;>
    simp [h,h'] at h₀ h₁ ⊢ <;> omega

theorem rung_internal {i k : ℕ} (hk : k ≤ w i + w (i+1))
    (hm : Mixed C.col (rung Z i k)) : 0 < k ∧ k < w i + w (i+1) := by
  rw [rung,mixed_pair] at hm
  constructor
  · by_contra! h
    have : k = 0 := by omega
    simp [this,(Z i).a0,(Z i).b0,C.bottom] at hm
  · by_contra! h
    simp [le_antisymm hk h,(Z i).alast,(Z i).blast,C.top] at hm

theorem edge_type {u : Set Node} (hm : Mixed C.col u) (hf : ∃ q, u ⊆ face Z q) :
    (∃ i j, j < w i ∧ u = wall i j) ∨
    (∃ i k, 0 < k ∧ k < w i + w (i+1) ∧ u = rung Z i k) := by
  obtain ⟨q,hq⟩ := hf
  rcases (classify Z q hm.ncard).mp hq with e|e|⟨e,_⟩|⟨e,_⟩ <;> subst u
  · obtain ⟨hp,hl⟩ := rung_internal Z C q.property.le hm
    exact .inr ⟨_,_,hp,hl,rfl⟩
  · obtain ⟨hp,hl⟩ := rung_internal Z C (k := q.val.2+1) q.property hm
    exact .inr ⟨_,_,hp,hl,rfl⟩
  · exact .inl ⟨_,_,wall_bound Z hq,rfl⟩
  · exact .inl ⟨_,_,wall_bound Z hq,rfl⟩

def mesh : Mesh Node (Face w) where
  face := face Z
  triangle := triangle Z
  injective := face_injective Z
  col := C.col
  o := wall 0 C.gate
  mixed := (gate_iff C C.bound).mpr rfl
  one := wall_one Z C.bound
  two u hm hn hf := by
    rcases edge_type Z C hm hf with ⟨i,j,hj,rfl⟩ | ⟨i,k,hp,hl,rfl⟩
    · cases i with
      | zero => exact (hn (congrArg (wall 0) ((gate_iff C hj).mp hm))).elim
      | succ i => exact wall_two Z hj
    · exact rung_two Z hl hp

theorem vert_type (u : Vert (mesh Z C)) :
    (∃ i j, j < w i ∧ u.val = wall i j) ∨
    (∃ i k, 0 < k ∧ k < w i + w (i+1) ∧ u.val = rung Z i k) :=
  edge_type Z C u.property.1 u.property.2

end Quadrisecants.Zipper
