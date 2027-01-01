import Mathlib.Order.Filter.Cofinite

/-!
# Following a ray in a graph

The initial vertex has just one neighbor. At every other vertex reached
along an edge there is exactly one way to continue without reversing that
edge. A first repeated vertex would contradict one of these two uniqueness
properties. In particular, the walk eventually leaves every finite set.
-/

namespace Quadrisecants.RayWalk

open Filter

variable {V : Type*} {R : V → V → Prop} {o : V} {f : ℕ → V}

theorem avoids_finite (hf : Function.Injective f) (S : Set V) (hS : S.Finite) :
    ∀ᶠ n in atTop, f n ∉ S := by
  rw [← Nat.cofinite_eq_atTop]
  exact hf.tendsto_cofinite.eventually hS.eventually_cofinite_notMem

/-- Finite sublevels suffice. The rank need not increase at every step. -/
theorem tendsto_rank (hf : Function.Injective f) (rank : V → ℕ)
    (hfin : ∀ k, {v | rank v ≤ k}.Finite) :
    Tendsto (rank ∘ f) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  exact (avoids_finite hf _ (hfin k)).mono fun _ hn => (lt_of_not_ge hn).le

private theorem fresh (hs : ∀ {u v}, R u v → R v u) (hi : ∀ v, ¬ R v v)
    (ho : ∃! v, R o v)
    (step : ∀ {u v}, R u v → v ≠ o → ∃! w, R v w ∧ w ≠ u)
    (h0 : f 0 = o) (n : ℕ)
    (adj : ∀ i ≤ n, R (f i) (f (i + 1)))
    (inj : ∀ i j, i < j → j ≤ n + 1 → f i ≠ f j)
    (edge : R (f (n + 1)) (f (n + 2))) (skip : f (n + 2) ≠ f n) :
    ∀ i < n + 2, f i ≠ f (n + 2) := by
  intro i hi' he
  have back : R (f i) (f (n + 1)) := by rw [he]; exact hs edge
  by_cases hlast : i = n + 1
  · subst i
    exact hi _ back
  by_cases hprev : i = n
  · subst i
    exact skip he.symm
  have hold : i < n := by omega
  cases i with
  | zero =>
    have first := adj 0 (Nat.zero_le _)
    rw [h0] at first back
    exact inj 1 (n + 1) (by omega) le_rfl (ho.unique first back)
  | succ j =>
    have hne : f (j + 1) ≠ o := by
      rw [← h0]
      exact (inj 0 (j + 1) (by omega) (by omega)).symm
    have one := step (adj j (by omega)) hne
    have orig : R (f (j + 1)) (f (j + 2)) ∧ f (j + 2) ≠ f j :=
      ⟨adj (j + 1) (by omega), (inj j (j + 2) (by omega) (by omega)).symm⟩
    have other : R (f (j + 1)) (f (n + 1)) ∧ f (n + 1) ≠ f j :=
      ⟨back, (inj j (n + 1) (by omega) le_rfl).symm⟩
    exact inj (j + 2) (n + 1) (by omega) le_rfl (one.unique orig other)

/-- Starting at the unique edge out of `o` gives an infinite simple walk.
Only vertices with an incident edge require a continuation rule. -/
theorem exists_walk (hs : ∀ {u v}, R u v → R v u) (hi : ∀ v, ¬ R v v)
    (ho : ∃! v, R o v)
    (step : ∀ {u v}, R u v → v ≠ o → ∃! w, R v w ∧ w ≠ u) :
    ∃ f : ℕ → V, f 0 = o ∧ (∀ n, R (f n) (f (n + 1))) ∧
      (∀ n, f (n + 2) ≠ f n) ∧ Function.Injective f ∧
      ∀ S : Set V, S.Finite → ∀ᶠ n in atTop, f n ∉ S := by
  classical
  obtain ⟨first, hfirst⟩ := ho.exists
  let next := fun u v => if h : R u v ∧ v ≠ o then (step h.1 h.2).exists.choose else o
  have follows {u v} (huv : R u v) (hv : v ≠ o) : R v (next u v) ∧ next u v ≠ u := by
    have ok : R u v ∧ v ≠ o := ⟨huv, hv⟩
    simp only [next, dite_eq_left ok]
    exact (step huv hv).exists.choose_spec
  let edges : ℕ → V × V := Nat.rec (motive := fun _ => V × V) (o, first)
    (fun _ p => (p.2, next p.1 p.2))
  let f : ℕ → V := fun n => (edges n).1
  have h0 : f 0 = o := rfl
  have h1 : R (f 0) (f 1) := hfirst
  have initial_segment (n : ℕ) : (∀ i ≤ n, R (f i) (f (i + 1))) ∧
      ∀ i j, i < j → j ≤ n + 1 → f i ≠ f j := by
    induction n with
    | zero =>
      constructor
      · intro i h
        have : i = 0 := by omega
        subst i
        exact h1
      · intro i j hij hj he
        have h₀ : i = 0 := by omega
        have h₁ : j = 1 := by omega
        subst i j
        exact hi _ (he ▸ h1 : R (f 1) (f 1))
    | succ n ih =>
      obtain ⟨adj, inj⟩ := ih
      have hne : f (n + 1) ≠ o := by
        rw [← h0]
        exact (inj 0 (n + 1) (by omega) le_rfl).symm
      have ext : R (f (n + 1)) (f (n + 2)) ∧ f (n + 2) ≠ f n :=
        follows (adj n le_rfl) hne
      constructor
      · intro i hi'
        rcases hi'.eq_or_lt with rfl | h
        · exact ext.1
        · exact adj i (by omega)
      · intro i j hij hj
        rcases hj.eq_or_lt with rfl | h
        · exact fresh (R := R) hs hi ho step h0 n adj inj ext.1 ext.2 i hij
        · exact inj i j hij (by omega)
  have inj : Function.Injective f := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact ((initial_segment j).2 i j h (by omega) hij).elim
    · exact h
    · exact ((initial_segment i).2 j i h (by omega) hij.symm).elim
  exact ⟨f, h0, fun n => (initial_segment n).1 n le_rfl,
    fun n => inj.ne (show n + 2 ≠ n by omega), inj, avoids_finite inj⟩

end Quadrisecants.RayWalk
