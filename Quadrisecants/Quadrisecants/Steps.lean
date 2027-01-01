import Quadrisecants.Ladder
import Mathlib.Data.Set.Card

/-!
# Each row interval occurs exactly once in a strip
-/
namespace Quadrisecants.Zipper

open Set

namespace Path

variable {m n : ℕ} (z : Path m n)

theorem sum (k : ℕ) (hk : k ≤ m+n) : z.a k + z.b k = k := by
  induction k with
  | zero => rw [z.a0,z.b0]
  | succ k ih =>
    specialize ih (by omega)
    rcases z.step k hk with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> omega

theorem mono {k l : ℕ} (h : k ≤ l) (hl : l ≤ m+n) :
    z.a k ≤ z.a l ∧ z.b k ≤ z.b l := by
  induction l, h using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ l _ ih =>
    specialize ih (by omega)
    rcases z.step l hl with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;> constructor <;> omega

private theorem hit {L j : ℕ} (a : ℕ → ℕ) (h0 : a 0 = 0)
    (hs : ∀ k, k < L → a (k+1) = a k ∨ a (k+1) = a k+1)
    (h : j < a L) : ∃! k, k < L ∧ a k = j ∧ a (k+1) = j+1 := by
  induction L with
  | zero => omega
  | succ L ih =>
    have step := hs L (by omega)
    have rest : ∀ k, k < L → a (k+1) = a k ∨ a (k+1) = a k+1 :=
      fun k hk => hs k (by omega)
    by_cases hj : j < a L
    · obtain ⟨k,⟨hk,hk₁,hk₂⟩,hu⟩ := ih rest hj
      refine ⟨k,⟨by omega,hk₁,hk₂⟩,?_⟩
      rintro l ⟨hl,hl₁,hl₂⟩
      apply hu l
      exact ⟨by by_contra he; have : l = L := by omega
                subst l; omega,hl₁,hl₂⟩
    · refine ⟨L,⟨by omega,by omega,by omega⟩,?_⟩
      rintro l ⟨hl,hl₁,hl₂⟩
      by_contra hne
      have hb : l+1 ≤ L := by omega
      have low : a (l+1) ≤ a L := by
        clear ih step h hj hl hne hs
        induction L, hb using Nat.le_induction with
        | base => exact le_rfl
        | succ t _ iht =>
          have e := rest t (by omega)
          have := iht (fun k hk => rest k (by omega))
          omega
      omega

theorem left_unique (j : ℕ) (hj : j < m) :
    ∃! k, k < m+n ∧ z.a k = j ∧ z.a (k+1) = j+1 := by
  apply hit z.a z.a0 _ (z.alast.symm ▸ hj : j < z.a (m+n))
  intro k hk
  rcases z.step k hk with e | e
  · exact Or.inr e.1
  · exact Or.inl e.1

theorem right_unique (j : ℕ) (hj : j < n) :
    ∃! k, k < m+n ∧ z.b k = j ∧ z.b (k+1) = j+1 := by
  apply hit z.b z.b0 _ (z.blast.symm ▸ hj : j < z.b (m+n))
  intro k hk
  rcases z.step k hk with e | e
  · exact Or.inl e.2
  · exact Or.inr e.2

end Path

variable {w : ℕ → ℕ} (Z : Rows w) {i j k l : ℕ}

theorem wall_card (i j : ℕ) : (wall i j).ncard = 2 :=
  ncard_pair (by simp)

theorem rung_card (i k : ℕ) : (rung Z i k).ncard = 2 :=
  ncard_pair (by simp)

theorem wall_ne_rung : wall i j ≠ rung Z k l := by
  intro e
  have h := e.symm.subset
  have h₁ := h (mem_insert _ _)
  have h₂ := h (mem_insert_of_mem _ (mem_singleton _))
  simp only [wall, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
  omega

theorem wall_eq : wall i j = wall k l ↔ i = k ∧ j = l := by
  refine ⟨fun e => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  have h₁ := e.subset (mem_insert _ _)
  have h₂ := e.symm.subset (mem_insert _ _)
  simp only [wall, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
  constructor <;> omega

theorem rung_eq (hj : j ≤ w i + w (i+1)) (hl : l ≤ w k + w (k+1)) :
    rung Z i j = rung Z k l ↔ i = k ∧ j = l := by
  refine ⟨fun e => ?_, by rintro ⟨rfl,rfl⟩; rfl⟩
  have h₁ := e.subset (mem_insert _ _)
  have h₂ := e.subset (mem_insert_of_mem _ (mem_singleton _))
  simp only [rung, mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
  have : i = k := by omega
  subst k
  have := (Z i).sum j hj
  have := (Z i).sum l hl
  exact ⟨rfl,by omega⟩

end Quadrisecants.Zipper
