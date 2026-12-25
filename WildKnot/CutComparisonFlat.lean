module

public import WildKnot.CutComparisonMatrix

@[expose] public section

/-!
# Twisted acyclicity of the relative narrow singular complex

A continuous periodic circle-valued map defines integer transport on
incidences. The small phase diameter makes the transport a cocycle.
This works with repeated faces and requires no local finiteness.
-/

namespace WildKnot.Cut.Orbit
open Standard Singular Set
noncomputable section

variable {η : ℝ} {n r : ℕ} {L : Lift η}

def representative (a : Angle) : ℝ := (AddCircle.equivIco (1:ℝ) 0 a).val

@[simp] theorem representative_coe (a : Angle) : (representative a : Angle) = a :=
  AddCircle.coe_equivIco

/-- Integer change of branch on going from a to b. -/
def transport (a b : Angle) : ℤ := round (representative a - representative b)

theorem error_eq_dist (a b : Angle) :
    |representative a - representative b - (transport a b : ℝ)| = dist a b := by
  rw [transport,← UnitAddCircle.norm_eq,AddCircle.coe_sub,representative_coe,
    representative_coe,dist_eq_norm]

theorem cocycle {a b c : Angle} (hab : dist a b < 1/3) (hbc : dist b c < 1/3)
    (hac : dist a c < 1/3) : transport a b + transport b c = transport a c := by
  obtain ⟨hl,hu⟩ := abs_lt.mp ((error_eq_dist a b).trans_lt hab)
  obtain ⟨hl',hu'⟩ := abs_lt.mp ((error_eq_dist b c).trans_lt hbc)
  obtain ⟨hl'',hu''⟩ := abs_lt.mp ((error_eq_dist a c).trans_lt hac)
  have h₁ : (-1:ℤ) < transport a b + transport b c - transport a c := by
    exact_mod_cast (show (-1:ℝ) < (transport a b : ℝ) + transport b c - transport a c by linarith)
  have h₂ : transport a b + transport b c - transport a c < 1 := by
    exact_mod_cast (show (transport a b : ℝ) + transport b c - transport a c < 1 by linarith)
  omega

def pick (i : Index L n) := ((least i.property.2.1).1).choose

theorem pick_mem (i : Index L n) : pick i ∈ slice n :=
  ((least i.property.2.1).1).choose_spec.1

def angle (i : Index L n) := L.phase (i.val.val (pick i))

def twist (i : Index L (n+1)) (j : Index L n) : ℤ := transport (angle i) (angle j)

theorem projected_support {I : Type} {w : I → ℝ} {x : Deck.Chain I} {j : I}
    (h : (Deck.project r w x).val j ≠ 0) : ∃ m, (j,m) ∈ x.support := by
  classical
  by_contra hn
  apply h
  rw [Deck.project,Finsupp.linearCombination_apply,Finsupp.sum,Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  rintro ⟨l,m⟩ hp
  have hne : j ≠ l := fun he => hn ⟨m,by rw [he]; exact hp⟩
  rw [← Rat.cast_smul_eq_qsmul Coeff,smul_smul,Submodule.coe_smul,Pi.smul_apply,Deck.unit_val,
    ite_eq_right hne,smul_zero]

theorem incidence {i : Index L (n+1)} {j : Index L n}
    (h : (matrix L r n).down.entry i j ≠ 0)
    (u : Orthant n) (hu : u ∈ slice n) :
    ∃ v ∈ slice (n+1), L.phase (i.val.val v) = L.phase (j.val.val u) := by
  change (Deck.project r (weight r) (read L n (boundary n (gen i.val)))).val j ≠ 0 at h
  obtain ⟨m,hm⟩ := projected_support h
  obtain ⟨k,hk⟩ := face_of_support (read_support hm)
  refine ⟨ins k u,(ins_sum k u).trans hu,?_⟩
  change L.phase ((i.val.face k).val u) = _
  rw [hk,decode,shift_val _ _ hu,L.invariant]

theorem flat : Deck.Flat (matrix L r (n+1)) (matrix L r n) twist twist := by
  intro i h
  refine ⟨transport (angle i) (angle h),fun j hij hjh => ?_⟩
  obtain ⟨v,hv,ev⟩ := incidence hij _ (pick_mem j)
  obtain ⟨w,hw,ew⟩ := incidence hjh _ (pick_mem h)
  obtain ⟨t,ht,et⟩ := incidence hij w hw
  apply cocycle
  · unfold angle
    rw [← ev]
    exact i.property.1.small _ (pick_mem i) _ hv
  · unfold angle
    rw [← ew]
    exact j.property.1.small _ (pick_mem j) _ hw
  · unfold angle
    rw [← ew,← et]
    exact i.property.1.small _ (pick_mem i) _ ht

def skeleton (L : Lift η) (r : ℕ) : Deck.Skeleton r where
  I₃ := Index L 4
  I₂ := Index L 3
  I₁ := Index L 2
  I₀ := Index L 1
  w₃ := weight r
  w₂ := weight r
  w₁ := weight r
  w₀ := weight r
  d₃ := matrix L r 3
  d₂ := matrix L r 2
  d₁ := matrix L r 1
  k₃ := twist
  k₂ := twist
  k₁ := twist
  chain₃ := chain
  chain₂ := chain
  flat₃ := flat
  flat₂ := flat

theorem cuts (L : Lift η) (hr : 0 < r) (hη : (r:ℝ)*η ≤ 1/32)
    (single : ∀ n ≤ 2, SingleLine L.line n) : (skeleton L r).Cuts :=
  ⟨cut_zero hr hη (single 0 (by decide)),cut hr hη (single 1 (by decide)),
    cut hr hη (single 2 (by decide))⟩

theorem acyclic (L : Lift η) (hr : 0 < r) (hη : (r:ℝ)*η ≤ 1/32)
    (single : ∀ n ≤ 2, SingleLine L.line n) :
    Function.Surjective (skeleton L r).cells.d₁.linear ∧
    Function.Exact (skeleton L r).cells.d₂.linear (skeleton L r).cells.d₁.linear ∧
    Function.Exact ((skeleton L r).d₃.down.twist (skeleton L r).k₃).linear
      (skeleton L r).cells.d₂.linear :=
  (cuts L hr hη single).acyclic

end
end WildKnot.Cut.Orbit
