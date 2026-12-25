module

public import WildKnot.EnergyHeights
public import WildKnot.ExtendCellsComparison

@[expose] public section

/-!
# Completing twisted singular chains

An incidence coefficient from a simplex to a face preserves the lower
bound on the height of a lifted chain. This works for degenerate faces
and for loops as well, since cancellation only increases the order.
-/

namespace WildKnot.Energy
open PathBar Chains HahnSeries Set
noncomputable section

variable {ι X : Type} [TopologicalSpace X]

def Good (a : ℝ) (w : ι → ℝ) (P : ι → Prop) (x : ι →₀ Coeff) : Prop :=
  ∀ i, x i ≠ 0 → P i ∧ a ≤ w i + ((x i).order : ℝ)

namespace Good
variable {x y : ι →₀ Coeff} {a : ℝ} {w : ι → ℝ} {P : ι → Prop}

theorem add (hx : Good a w P x) (hy : Good a w P y) : Good a w P (x+y) := by
  intro i h
  rw [Finsupp.add_apply] at h ⊢
  by_cases u : x i = 0
  · rw [u,zero_add] at h ⊢
    exact hy i h
  by_cases v : y i = 0
  · rw [v,add_zero] at h ⊢
    exact hx i h
  have hb := Int.cast_le (R := ℝ) |>.mpr (min_order_le_order_add h)
  rw [Int.cast_min] at hb
  refine ⟨(hx i u).1, le_trans ?_ (add_le_add_right hb _)⟩
  rw [← min_add_add_left]
  exact le_min (hx i u).2 (hy i v).2

theorem sub (hx : Good a w P x) (hy : Good a w P y) : Good a w P (x-y) := by
  rw [sub_eq_add_neg]
  apply hx.add
  intro i hi
  simp only [Finsupp.neg_apply,neg_ne_zero,order_neg] at hi ⊢
  exact hy i hi

theorem single {i : ι} (hp : P i) (h : a ≤ w i) : Good a w P (Finsupp.single i 1) := by
  intro j hj
  by_cases e : i = j
  · subst j
    exact ⟨hp,by simpa using h⟩
  · exact (hj (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem mul {i : ι} (hp : P i) {c : Coeff} (h : a ≤ w i + (c.order : ℝ)) :
    Good a w P (c • Finsupp.single i 1) := by
  rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  intro j hj
  by_cases e : i = j
  · subst j
    exact ⟨hp,by simpa using h⟩
  · exact (hj (Finsupp.single_eq_of_ne (Ne.symm e))).elim

end Good

variable (p : C(X,Target)) (r : ℕ)

abbrev character (r : ℕ) := angleCharacter t_ne (s_ne r)

theorem transport_order {x y : X} (e : Path x y) :
    ((Total.transport p angleRoutes (character r) e).order : ℝ) =
      (turns (e.map p.continuous) : ℝ) * r := by
  change ((MV.multiplier r
    (Standard.winding ContinuousMap.snd (angleRoutes.close (e.map p.continuous)))
    (turns (e.map p.continuous))).order : ℝ) = _
  rw [MV.multiplier_order,Int.cast_mul,Int.cast_natCast]

def wt₂ (f : C(Δ,X)) := floor p f * r
def wt₁ (e : Arrow X) := edgeMin p e.p * r
def wt₀ (x : X) := height (p x) * r

theorem endpoints (e : Arrow X) :
    Good (wt₁ p r e) (wt₀ p r) (fun x => x ∈ range e.p)
      (Total.vertexBd p angleRoutes (character r) (Finsupp.single e 1)) := by
  obtain ⟨x,y,a⟩ := e
  rw [show Finsupp.single (⟨x,y,a⟩ : Arrow X) (1:Coeff) = Total.arrow a from rfl,
    Total.vertexBd_arrow]
  refine Good.sub (Good.mul ⟨1,a.target⟩ ?_) (Good.single ⟨0,a.source⟩ ?_)
  · rw [transport_order]
    simpa only [wt₁,wt₀,add_mul] using
      mul_le_mul_of_nonneg_right (edge_right p a) (Nat.cast_nonneg (α := ℝ) r)
  · exact mul_le_mul_of_nonneg_right (edge_left p a) (Nat.cast_nonneg r)

theorem faces (f : C(Δ,X)) :
    Good (wt₂ p r f) (wt₁ p r) (fun e => range e.p ⊆ range f)
      (Total.faceBd p angleRoutes (character r) (Finsupp.single f 1)) := by
  rw [Total.faceBd,Finsupp.linearCombination_single,one_smul]
  refine Good.add (Good.sub (Good.mul ?_ ?_) (Good.single ?_ ?_)) (Good.single ?_ ?_)
  · rintro _ ⟨t,rfl⟩
    exact ⟨Triangle.e₁₂ t,rfl⟩
  · rw [transport_order]
    simpa only [wt₂,wt₁,add_mul] using
      mul_le_mul_of_nonneg_right (floor_q p f) (Nat.cast_nonneg (α := ℝ) r)
  · rintro _ ⟨t,rfl⟩
    exact ⟨Triangle.e₀₂ t,rfl⟩
  · exact mul_le_mul_of_nonneg_right (floor_u p f) (Nat.cast_nonneg r)
  · rintro _ ⟨t,rfl⟩
    exact ⟨Triangle.e₀₁ t,rfl⟩
  · exact mul_le_mul_of_nonneg_right (floor_p p f) (Nat.cast_nonneg r)

def cells : Cells :=
  extendCells (wt₂ p r) (wt₁ p r) (wt₀ p r)
    (Total.faceBd p angleRoutes (character r)) (Total.vertexBd p angleRoutes (character r))
    (Total.sq p angleRoutes (character r))
    (fun f e h => (faces p r f e h).2) (fun e x h => (endpoints p r e x h).2)

def part (U : Set X) : (cells p r).Part where
  S₂ := {f : C(Δ,X) | range f ⊆ U}
  S₁ := {e : Arrow X | range e.p ⊆ U}
  S₀ := U
  face₂ f hf e h := (faces p r f e h).1.trans hf
  face₁ e he x h := he (endpoints p r e x h).1

def finiteEquiv : (Total.complex p angleRoutes (character r)).H₁ ≃ₗ[Coeff]
    (cells p r).all.finiteComplex.H₁ :=
  extendCells_allEquiv (wt₂ p r) (wt₁ p r) (wt₀ p r)
    (Total.faceBd p angleRoutes (character r)) (Total.vertexBd p angleRoutes (character r))
    (Total.sq p angleRoutes (character r))
    (fun f e h => (faces p r f e h).2) (fun e x h => (endpoints p r e x h).2)

end
end WildKnot.Energy
