module

public import Simple.Fusion

@[expose] public section

/-!
# One-sided separation with varying coefficients

The high rank on one branch uses a designated phase. On the other branch
we may use any admissible phase, even a different one at every exponent.
Encode each bit together with its complement so that for any two distinct
words there is a trial in either prescribed direction.
-/

namespace WildKnot.Multiplicity
open Set Filter Simple
noncomputable section

structure Trials (test rank : Choices → ℕ → ℕ) (R : Choices → ℕ → ℕ → Prop) : Prop where
  fixed : ∀ {a b n}, Agree (n+1) a b → test a n = test b n
  large : ∀ a n, n+1 ≤ rank a (test a n)
  small : ∀ a n, ∃ B : ℕ, ∀ r, ∀ᶠ k in atTop,
    ∀ b, Agree n a b → b n = k → ∀ t, R b r t → t ≤ B

private structure Family where
  n : ℕ
  choose : Words → Choices
  finite : (range choose).Finite

variable {test rank : Choices → ℕ → ℕ} {R : Choices → ℕ → ℕ → Prop}

/-- At stage m we read bit i and make the discrepancy greater than m
between every branch reading true and every branch reading false. -/
private theorem split (h : Trials test rank R) (F : Family) (i m : ℕ) :
    ∃ G : Family, F.n < G.n ∧ (∀ w, Agree F.n (F.choose w) (G.choose w)) ∧
      ∀ x y : Words, x i = true → y i = false →
      ∀ a b, Agree G.n (G.choose x) a → Agree G.n (G.choose y) b →
        ∃ r, ∀ t, R b r t → t + m < rank a r := by
  choose bound hb using fun a => h.small a F.n
  obtain ⟨B,hB⟩ := (F.finite.image bound).bddAbove
  let j := F.n + B + m
  let idx := fun a => test a j
  have key : ∀ᶠ k in atTop, ∀ c ∈ range F.choose, ∀ d ∈ range F.choose,
      ∀ b, Agree F.n c b → b F.n = k → ∀ t, R b (idx d) t → t ≤ bound c := by
    apply F.finite.eventually_all.mpr
    intro c _
    exact F.finite.eventually_all.mpr fun d _ => hb c (idx d)
  obtain ⟨k,hk⟩ := key.exists
  let adjust := fun (a : Choices) => Function.update a F.n k
  let g : Words → Choices := fun x => if x i then F.choose x else adjust (F.choose x)
  have fin : (range g).Finite := by
    refine (F.finite.union (F.finite.image adjust)).subset ?_
    rintro _ ⟨x,rfl⟩
    unfold g
    split
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_image_of_mem _ (mem_range_self x))
  have old (x) : Agree F.n (F.choose x) (g x) := by
    intro l hl
    unfold g adjust
    split
    · rfl
    · exact (Function.update_of_ne hl.ne _ _).symm
  refine ⟨⟨j+1,g,fin⟩,show F.n < j+1 by unfold j; omega,old,?_⟩
  intro x y hx hy a b ha hb'
  change Agree (j+1) (g x) a at ha
  change Agree (j+1) (g y) b at hb'
  rw [show g x = F.choose x by simp [g,hx]] at ha
  have hc : Agree F.n (F.choose y) b :=
    fun l hl => (old y l hl).trans (hb' l (by unfold j; omega))
  have hd : b F.n = k := by
    rw [← hb' F.n (by unfold j; omega)]
    simp [g,hy,adjust]
  refine ⟨idx (F.choose x),fun t ht => ?_⟩
  have small := (hk _ (mem_range_self y) _ (mem_range_self x) b hc hd t ht).trans
    (hB (mem_image_of_mem _ (mem_range_self y)))
  have large := h.large a j
  rw [← h.fixed ha] at large
  exact lt_of_lt_of_le (by unfold j; omega : t + m < j + 1) large

private def encode (x : Words) : Words := fun i =>
  if (Nat.unpair i).2 = 0 then x (Nat.unpair i).1 else !(x (Nat.unpair i).1)

theorem Trials.separate (h : Trials test rank R) :
    ∃ f : Words → Choices, ∀ x y, (∃ C : ℕ, ∀ r, ∃ t, R (f y) r t ∧
      rank (f x) r ≤ t + C) → x = y := by
  choose step hs using fun m (F : Family) => split h F (Nat.unpair m).1 m
  let A := Nat.rec (motive := fun _ => Family)
    ⟨0,fun _ => 0,finite_range_const⟩ step
  have inc : StrictMono (fun m => (A m).n) :=
    strictMono_nat_of_lt_succ fun m => (hs m (A m)).1
  have stable (x : Words) (l m : ℕ) (hlm : l ≤ m) :
      Agree (A l).n ((A l).choose x) ((A m).choose x) := by
    intro i hi
    induction m, hlm using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ih.trans ((hs j (A j)).2.1 x i (hi.trans_le (inc.monotone hj)))
  let f : Words → Choices := fun x i => (A (i+1)).choose x i
  have lim (x : Words) (l : ℕ) : Agree (A l).n ((A l).choose x) (f x) := by
    intro i hi
    rcases le_total l (i+1) with he|he
    · exact stable x l _ he i hi
    · exact (stable x _ _ he i ((Nat.lt_succ_self i).trans_le (inc.id_le (i+1)))).symm
  refine ⟨fun x => f (encode x),?_⟩
  rintro x y ⟨C,hC⟩
  have contra (i : ℕ) (hx : encode x i = true) (hy : encode y i = false) : False := by
    let m := Nat.pair i C
    have H := (hs m (A m)).2.2
    rw [show (Nat.unpair m).1 = i by simp [m]] at H
    obtain ⟨r,hr⟩ := H _ _ hx hy _ _ (lim _ (m+1)) (lim _ (m+1))
    obtain ⟨t,ht,hle⟩ := hC r
    exact (hr t ht).not_ge (hle.trans (Nat.add_le_add_left (Nat.right_le_pair i C) _))
  funext i
  cases hx : x i <;> cases hy : y i
  · rfl
  · exact (contra (Nat.pair i 1) (by simp [encode,hx]) (by simp [encode,hy])).elim
  · exact (contra (Nat.pair i 0) (by simp [encode,hx]) (by simp [encode,hy])).elim
  · rfl

end
end WildKnot.Multiplicity
