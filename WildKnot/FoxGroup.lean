module

public import WildKnot.FoxBar

@[expose] public section

/-!
# The group of the signed Wirtinger presentation

The word congruence gives a group. Its sheet action and character descend from
the free words and give an actual instance of the bar comparison. To transport
the comparison along a group isomorphism it suffices to check the character and
action on the nine positive generators.
-/

namespace WildKnot.Fox

open Pattern Letter
noncomputable section

def presentation : Setoid Word := ⟨Same, Same.refl, Same.symm, Same.trans⟩

/-- The quotient by free cancellation and the crossing equations. -/
abbrev Link := Quotient presentation

namespace Link

def word (u : Word) : Link := Quotient.mk presentation u

theorem word_eq (u v : Word) : word u = word v ↔ Same u v := ⟨Quotient.exact,Quotient.sound (s := presentation)⟩

instance : Monoid Link where
  one := word []
  mul x y := Quotient.liftOn₂ x y (fun u v => word (u ++ v))
    (fun _ _ _ _ h k => (word_eq _ _).mpr (Same.append h k))
  one_mul x := Quotient.inductionOn x fun _ => rfl
  mul_one x := Quotient.inductionOn x fun u => congrArg word (List.append_nil u)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun u v w =>
    congrArg word (List.append_assoc u v w)

theorem word_append (u v : Word) : word (u ++ v) = word u * word v := rfl

theorem word_cons (l : Letter) (u : Word) : word (l :: u) = word [l] * word u := rfl

theorem left_inverse (g : Link) : ∃ y, y * g = 1 := by
  obtain ⟨u,rfl⟩ := (show Function.Surjective word from Quotient.mk_surjective) g
  induction u with
  | nil => exact ⟨1,one_mul _⟩
  | cons l u ih =>
    obtain ⟨y,hy⟩ := ih
    have h : word [inverse l] * word [l] = 1 := by
      have e := Same.cancel (inverse l)
      rw [inverse_inverse] at e
      exact (word_eq _ _).mpr e
    refine ⟨y * word [inverse l], ?_⟩
    rw [word_cons l u,mul_assoc,← mul_assoc (word [inverse l]),h,one_mul,hy]

instance : Group Link where
  inv g := (left_inverse g).choose
  inv_mul_cancel g := (left_inverse g).choose_spec

theorem negative (a : Arc) : word [neg a] = (word [pos a])⁻¹ :=
  eq_inv_of_mul_eq_one_left ((word_eq _ _).mpr (.cancel (neg a)))

/-- The group character determined by the two meridian multipliers. -/
def weight {T S : Coeff} (hT : T ≠ 0) (hS : S ≠ 0) : Link →* Coeff where
  toFun g := Quotient.liftOn g (character T S) fun u v h => by
    rw [character_count hT hS,character_count hT hS,count_same false h,count_same true h]
  map_one' := rfl
  map_mul' g k := Quotient.inductionOn₂ g k (character_append T S)

variable {r : ℕ} (σ : Equiv.Perm (Fin r))

def action (j : Fin r) (g : Link) : Fin r :=
  Quotient.liftOn g (sheet σ j) fun _ _ h =>
    (respects σ t (s 1) t_ne (s_ne 1) h j).1

variable {T S : Coeff} (hT : T ≠ 0) (hS : S ≠ 0)

def system : System Link r where
  act := action σ
  act_id _ := rfl
  act_mul j g k := Quotient.inductionOn₂ g k (sheet_append σ j)
  χ := weight hT hS

def presents : Presents (system σ hT hS) σ T S where
  value := word
  onto := Quotient.mk_surjective
  identity := rfl
  concat := word_append
  equality := word_eq
  action _ _ := rfl
  monodromy _ := rfl

/-- The first homology of the action groupoid of the presented group is
nonzero, in either convention for positive meridians. -/
theorem both (hr : 0 < r) :
    Nontrivial (system σ t_ne (s_ne 1)).bar.H₁ ∧
    Nontrivial (system σ (inv_ne_zero t_ne) (inv_ne_zero (s_ne 1))).bar.H₁ := by
  obtain ⟨h₁,h₂⟩ := Cover.both σ hr
  exact ⟨(presents σ t_ne (s_ne 1)).matrixEquiv.toEquiv.nontrivial,
    (presents σ (inv_ne_zero t_ne) (inv_ne_zero (s_ne 1))).matrixEquiv.toEquiv.nontrivial⟩

section Transport

variable {G : Type} [Group G] {D : System G r} (e : Link ≃* G)
    (ha : ∀ j a, D.act j (e (word [pos a])) = step σ j (pos a))
    (hc : ∀ a, D.χ (e (word [pos a])) = multiplier T S (pos a))

include ha in
theorem act_letter (j : Fin r) (l : Letter) :
    D.act j (e (word [l])) = step σ j l := by
  cases l with
  | pos a => exact ha j a
  | neg a =>
    have h := D.act_mul j (e (word [neg a])) (e (word [pos a]))
    rw [ha,negative,map_inv,inv_mul_cancel,D.act_id] at h
    have h' := congrArg (fun k => step σ k (neg a)) h
    have cancel (k) : step σ (step σ k (pos a)) (neg a) = k := step_inverse σ k (pos a)
    simp only [cancel] at h'
    rw [negative,map_inv]
    exact h'.symm

include hc in
theorem χ_letter (l : Letter) :
    D.χ (e (word [l])) = multiplier T S l := by
  cases l with
  | pos a => exact hc a
  | neg a =>
    rw [negative,map_inv,MonoidHom.map_inv,hc]
    by_cases h : a.val < 6 <;> simp [multiplier,h]

/-- For another group with a known presentation isomorphism, verification of
monodromy and local coefficients reduces to the nine positive generators. -/
def viaIso (ha : ∀ j a, D.act j (e (word [pos a])) = step σ j (pos a))
    (hc : ∀ a, D.χ (e (word [pos a])) = multiplier T S (pos a)) :
    Presents D σ T S where
  value u := e (word u)
  onto := e.surjective.comp (show Function.Surjective word from Quotient.mk_surjective)
  identity := map_one e
  concat u v := by rw [word_append,map_mul]
  equality u v := (e.injective.eq_iff).trans (word_eq u v)
  action j u := by
    induction u generalizing j with
    | nil => exact (congrArg (D.act j) (map_one e)).trans (D.act_id j)
    | cons l u ih =>
      rw [word_cons l u,map_mul,D.act_mul,act_letter σ e ha,ih,sheet]
  monodromy u := by
    induction u with
    | nil => exact (congrArg D.χ (map_one e)).trans (map_one D.χ)
    | cons l u ih => rw [word_cons l u,map_mul,map_mul,χ_letter e hc,ih,character]

end Transport
end Link
end
end WildKnot.Fox
