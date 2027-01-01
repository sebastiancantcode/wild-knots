import Mathlib.Data.Int.Interval
import Quadrisecants.LiftedSplitSupport

/-!
# Finite fillings of ordinary two-cycles in the cubic lattice

Label a face by its normal axis and the cube just above it. Integrate
the first family of face coefficients in the first coordinate. The two
edge equations containing this coordinate determine the remaining
differences and force the primitive to vanish at both ends.
-/

namespace Quadrisecants.LiftedSplit.Grid
noncomputable section

inductive Axis | x | y | z
  deriving DecidableEq

open Axis
abbrev Cube := ℤ × ℤ × ℤ
abbrev Face := Axis × Cube

def below : Face → Cube
  | (.x,i,j,k) => (i-1,j,k)
  | (.y,i,j,k) => (i,j-1,k)
  | (.z,i,j,k) => (i,j,k-1)

def sides : Cube → Finset Face
  | (i,j,k) => {(x,i,j,k), (y,i,j,k), (z,i,j,k), (x,i+1,j,k), (y,i,j+1,k), (z,i,j,k+1)}

variable {M : Type*} [AddCommGroup M]

def grad (v : Cube →₀ M) (f : Face) : M := v f.2 - v (below f)

theorem grad_finite (v : Cube →₀ M) : (Function.support (grad v)).Finite := by
  apply (v.support.biUnion sides).finite_toSet.subset
  intro f hf
  have h : v f.2 ≠ 0 ∨ v (below f) ≠ 0 := by
    by_contra! hh
    exact hf (by rw [grad, hh.1, hh.2, sub_self])
  apply Finset.mem_biUnion.mpr
  rcases h with h|h
  · refine ⟨f.2, Finsupp.mem_support_iff.mpr h, ?_⟩
    obtain ⟨a,i,j,k⟩ := f
    cases a <;> simp [sides]
  · refine ⟨below f, Finsupp.mem_support_iff.mpr h, ?_⟩
    obtain ⟨a,i,j,k⟩ := f
    cases a <;> simp [below, sides]

def boundaryOver (R : Type*) [Ring R] [Module R M] : (Cube →₀ M) →ₗ[R] Face →₀ M where
  toFun v := Finsupp.ofSupportFinite (grad v) (grad_finite v)
  map_add' v w := by
    ext f
    exact add_sub_add_comm (v f.2) (w f.2) (v (below f)) (w (below f))
  map_smul' a v := by
    ext f
    exact (smul_sub a (v f.2) (v (below f))).symm

abbrev boundary := boundaryOver (M := ℚ) ℚ

theorem boundary_apply (v : Cube →₀ ℚ) (f : Face) :
    boundary v f = v f.2 - v (below f) := rfl

/-- The two families of edge equations needed to fill a finite cycle. -/
structure Closed (f : Face →₀ M) : Prop where
  xy : ∀ i j k, f (x,i,j,k) - f (x,i,j-1,k) = f (y,i,j,k) - f (y,i-1,j,k)
  xz : ∀ i j k, f (x,i,j,k) - f (x,i,j,k-1) = f (z,i,j,k) - f (z,i-1,j,k)

def Enclosed (f : Face →₀ M) (n : ℤ) : Prop :=
  ∀ a i j k, f (a,i,j,k) ≠ 0 → -n ≤ i ∧ i ≤ n ∧ -n ≤ j ∧ j ≤ n ∧ -n ≤ k ∧ k ≤ n

theorem enclosed (f : Face →₀ M) : ∃ n, Enclosed f n := by
  suffices h : ∀ s : Finset Face, ∃ n : ℤ, ∀ a i j k, (a,i,j,k) ∈ s →
      -n ≤ i ∧ i ≤ n ∧ -n ≤ j ∧ j ≤ n ∧ -n ≤ k ∧ k ≤ n by
    obtain ⟨n,hn⟩ := h f.support
    exact ⟨n, fun a i j k h => hn a i j k (Finsupp.mem_support_iff.mpr h)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert p s _ ih =>
    obtain ⟨n,hn⟩ := ih
    obtain ⟨a,i,j,k⟩ := p
    refine ⟨max n (max i (max (-i) (max j (max (-j) (max k (-k)))))), ?_⟩
    intro b l m r h
    rcases Finset.mem_insert.mp h with he|hs
    · cases he
      omega
    · have := hn _ _ _ _ hs
      omega

def primitive (f : Face →₀ M) (n : ℤ) : Cube → M
  | (i,j,k) => ∑ a ∈ Finset.Icc (-n) i, f (x,a,j,k)

variable {f : Face →₀ M} {n : ℤ}

theorem primitive_zero (h : i < -n) (j k : ℤ) : primitive f n (i,j,k) = 0 := by
  simp [primitive, Finset.Icc_eq_empty_of_lt h]

theorem primitive_x (hf : Enclosed f n) (i j k : ℤ) :
    primitive f n (i,j,k) - primitive f n (i-1,j,k) = f (x,i,j,k) := by
  by_cases h : i < -n
  · have hz : f (x,i,j,k) = 0 := by
      by_contra hn
      exact h.not_ge (hf _ _ _ _ hn).1
    rw [primitive_zero h, primitive_zero (show i-1 < -n by omega), hz, sub_zero]
  · simp only [primitive]
    have eq : Finset.Icc (-n) i = insert i (Finset.Icc (-n) (i-1)) := by
      ext a
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [eq, Finset.sum_insert,
      add_sub_cancel_right]
    simp only [Finset.mem_Icc]
    omega

theorem vanishes (g : ℤ → M) (h : ∀ i, g i = g (i-1))
    (zero : ∀ i, i < -n → g i = 0) (i : ℤ) : g i = 0 := by
  have bound (m : ℕ) : ∀ j : ℤ, j < -n + m → g j = 0 := by
    induction m with
    | zero => simpa using zero
    | succ m ih =>
      intro j hj
      rw [h]
      exact ih (j-1) (by omega)
  exact bound (i+n+1).toNat i (by omega)

theorem primitive_y (hf : Enclosed f n) (hc : Closed f) (i j k : ℤ) :
    primitive f n (i,j,k) - primitive f n (i,j-1,k) = f (y,i,j,k) := by
  apply sub_eq_zero.mp
  refine vanishes (n := n) (fun a =>
    primitive f n (a,j,k) - primitive f n (a,j-1,k) - f (y,a,j,k)) ?_ ?_ i
  · intro a
    have h := hc.xy a j k
    rw [← primitive_x hf, ← primitive_x hf] at h
    rw [← sub_eq_zero, sub_sub_sub_comm, sub_sub_sub_comm (primitive f n (a,j,k)), h, sub_self]
  · intro a ha
    have hz : f (y,a,j,k) = 0 := by
      by_contra hn
      exact ha.not_ge (hf _ _ _ _ hn).1
    simp only [primitive_zero ha, hz, sub_zero]

theorem primitive_z (hf : Enclosed f n) (hc : Closed f) (i j k : ℤ) :
    primitive f n (i,j,k) - primitive f n (i,j,k-1) = f (z,i,j,k) := by
  apply sub_eq_zero.mp
  refine vanishes (n := n) (fun a =>
    primitive f n (a,j,k) - primitive f n (a,j,k-1) - f (z,a,j,k)) ?_ ?_ i
  · intro a
    have h := hc.xz a j k
    rw [← primitive_x hf, ← primitive_x hf] at h
    rw [← sub_eq_zero, sub_sub_sub_comm, sub_sub_sub_comm (primitive f n (a,j,k)), h, sub_self]
  · intro a ha
    have hz : f (z,a,j,k) = 0 := by
      by_contra hn
      exact ha.not_ge (hf _ _ _ _ hn).1
    simp only [primitive_zero ha, hz, sub_zero]

theorem primitive_finite (hf : Enclosed f n) (hc : Closed f) :
    (Function.support (primitive f n)).Finite := by
  have small (i j k : ℤ) (h : j < -n ∨ n < j ∨ k < -n ∨ n < k) :
      primitive f n (i,j,k) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    by_contra hn
    have := hf _ _ _ _ hn
    omega
  have large (i j k : ℤ) (hi : n < i) : primitive f n (i,j,k) = 0 := by
    refine vanishes (n := n) (fun a => primitive f n (i,a,k)) ?_
      (fun a ha => small i a k (Or.inl ha)) j
    intro a
    apply sub_eq_zero.mp
    rw [primitive_y hf hc]
    by_contra hn
    exact hi.not_ge (hf _ _ _ _ hn).2.1
  let s := Set.Icc (-n) n
  have hs : s.Finite := Set.finite_Icc _ _
  apply (hs.prod (hs.prod hs)).subset
  rintro ⟨i,j,k⟩ hn
  have h1 : ¬ i < -n := fun h => hn (primitive_zero h j k)
  have h2 : ¬ n < i := fun h => hn (large i j k h)
  have h3 := mt (small i j k) hn
  change (i ∈ s ∧ j ∈ s ∧ k ∈ s)
  simp only [s, Set.mem_Icc]
  omega

/-- Finite fillings over any abelian group, in particular the integers. -/
theorem fill (hc : Closed f) : ∃ v, boundaryOver ℤ v = f := by
  obtain ⟨n,hn⟩ := enclosed f
  refine ⟨Finsupp.ofSupportFinite (primitive f n) (primitive_finite hn hc), ?_⟩
  apply Finsupp.ext
  rintro ⟨a,i,j,k⟩
  cases a with
  | x => exact primitive_x hn i j k
  | y => exact primitive_y hn hc i j k
  | z => exact primitive_z hn hc i j k

theorem fill_over (R : Type*) [Ring R] [Module R M] (hc : Closed f) :
    ∃ v, boundaryOver R v = f := by
  obtain ⟨v,hv⟩ := fill hc
  exact ⟨v,hv⟩

end
end Quadrisecants.LiftedSplit.Grid
