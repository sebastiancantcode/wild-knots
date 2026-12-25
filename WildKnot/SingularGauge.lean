module

public import WildKnot.SingularPhase

@[expose] public section

/-!
# Comparing the two completed systems

The normalized multiplier is evaluated at the first vertex. The two
angular lifts on a simplex differ by the real correction and the sheet
integer of that vertex. Taking minima therefore costs at most the
uniform bound on the correction. Incidences are checked termwise, so
the argument includes triangles with coincident edges and loop edges.
-/

namespace WildKnot.Energy.PhaseChange
noncomputable section
open PathBar PathBar.Total Chains Chains.AngularChange Set

variable {X : Type} [TopologicalSpace X] {p q : C(X,Target)} (A : PhaseChange p q) (r : ℕ)

theorem change_bound (x : X) {a b : ℝ} (h : |b + A.sheet x - a| ≤ A.B) :
    |b * r + ((A.scalar r x).order : ℝ) - a * r| ≤ A.B * r := by
  rw [A.scalar_order,← add_mul,← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) r)]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

theorem vertex_bound (x : X) :
    |wt₀ q r x + ((A.scalar r x).order : ℝ) - wt₀ p r x| ≤ A.B * r := by
  apply A.change_bound
  rw [← A.sheet_eq,show height (q x) + (height (p x) - height (q x) - A.g x) -
    height (p x) = -A.g x by abel,abs_neg,← Real.norm_eq_abs]
  exact A.bound x

theorem edge_bound (e : Arrow X) :
    |wt₁ q r e + ((A.scalar r e.start).order : ℝ) - wt₁ p r e| ≤ A.B * r := by
  apply A.change_bound
  obtain ⟨t,ht⟩ := min_attained (lift p e.p).toContinuousMap
  obtain ⟨u,hu⟩ := min_attained (lift q e.p).toContinuousMap
  change edgeMin p e.p = lift p e.p t at ht
  change edgeMin q e.p = lift q e.p u at hu
  have bt := A.bound (e.p t)
  have bu := A.bound (e.p u)
  rw [Real.norm_eq_abs,abs_le] at bt bu
  rw [abs_le]
  exact ⟨by linarith [A.edge_difference e.p u,edge_le p e.p u],
    by linarith [A.edge_difference e.p t,edge_le q e.p t]⟩

theorem triangle_bound (f : C(Δ,X)) :
    |wt₂ q r f + ((A.scalar r (f (Triangle.e₀₁ 0))).order : ℝ) - wt₂ p r f| ≤ A.B * r := by
  apply A.change_bound
  let t := (triangle_min (plane p f)).choose
  let u := (triangle_min (plane q f)).choose
  have ht : floor p f = plane p f t := rfl
  have hu : floor q f = plane q f u := rfl
  have bt := A.bound (f t)
  have bu := A.bound (f u)
  rw [Real.norm_eq_abs,abs_le] at bt bu
  rw [abs_le]
  exact ⟨by linarith [A.plane_difference f u,floor_le p f u],
    by linarith [A.plane_difference f t,floor_le q f t]⟩

private theorem diagonal {ι : Type} (u : ι → Coeff) (i j : ι) :
    u i * Finsupp.single i (1 : Coeff) j = u j * Finsupp.single i (1 : Coeff) j := by
  classical
  by_cases h : j = i
  · rw [h]
  · rw [Finsupp.single_eq_of_ne h,mul_zero,mul_zero]

private theorem diagonal_mul {ι : Type} (u : ι → Coeff) (i j : ι) {c a b : Coeff}
    (h : c * a = u i * b) :
    c * (a * Finsupp.single i (1 : Coeff) j) =
      u j * (b * Finsupp.single i (1 : Coeff) j) := by
  rw [← mul_assoc,h,mul_assoc,mul_left_comm _ b,diagonal u i j,mul_left_comm b]

theorem endpoints (e : Arrow X) (x : X) :
    A.scalar r e.start * vertexBd q angleRoutes (character r) (Finsupp.single e 1) x =
    A.scalar r x * vertexBd p angleRoutes (character r) (Finsupp.single e 1) x := by
  simp only [vertexBd,Finsupp.linearCombination_single,one_smul,Finsupp.sub_apply,
    Finsupp.smul_apply,smul_eq_mul,vertex,mul_sub]
  exact congrArg₂ (· - ·) (diagonal_mul (A.scalar r) e.finish x (A.scalar_transport r e.p))
    (diagonal (A.scalar r) e.start x)

theorem faces (f : C(Δ,X)) (e : Arrow X) :
    A.scalar r (f (Triangle.e₀₁ 0)) * faceBd q angleRoutes (character r) (Finsupp.single f 1) e =
    A.scalar r e.start * faceBd p angleRoutes (character r) (Finsupp.single f 1) e := by
  simp only [faceBd,Finsupp.linearCombination_single,one_smul,Finsupp.add_apply,Finsupp.sub_apply,
    Finsupp.smul_apply,smul_eq_mul,arrow,mul_add,mul_sub]
  let u (a : Arrow X) := A.scalar r a.start
  exact congrArg₂ (· + ·)
    (congrArg₂ (· - ·) (diagonal_mul u ⟨_,_,Triangle.q f⟩ e (A.scalar_transport r (Triangle.p f)))
      (diagonal u ⟨_,_,Triangle.u f⟩ e))
    (diagonal u ⟨_,_,Triangle.p f⟩ e)

def vertices (S : Set X) : Gauge (wt₀ p r) (wt₀ q r) S S where
  index := Equiv.refl _
  factor x := A.scalar r x.val
  nonzero _ := A.scalar_ne _ _
  loss := A.B * r
  bound x := A.vertex_bound r x.val

def edges (S : Set (Arrow X)) : Gauge (wt₁ p r) (wt₁ q r) S S where
  index := Equiv.refl _
  factor e := A.scalar r e.val.start
  nonzero _ := A.scalar_ne _ _
  loss := A.B * r
  bound e := A.edge_bound r e.val

def triangles (S : Set C(Δ,X)) : Gauge (wt₂ p r) (wt₂ q r) S S where
  index := Equiv.refl _
  factor f := A.scalar r (f.val (Triangle.e₀₁ 0))
  nonzero _ := A.scalar_ne _ _
  loss := A.B * r
  bound f := A.triangle_bound r f.val

def gauge : (cells p r).all.Gauge (cells q r).all where
  g₀ := A.vertices r univ
  g₁ := A.edges r univ
  g₂ := A.triangles r univ
  compat₁ e x := A.endpoints r e.val x.val
  compat₂ f e := A.faces r f.val e.val

def partGauge (U : Set X) : (part p r U).Gauge (part q r U) where
  g₀ := A.vertices r U
  g₁ := A.edges r {e : Arrow X | range e.p ⊆ U}
  g₂ := A.triangles r {f : C(Δ,X) | range f ⊆ U}
  compat₁ e x := A.endpoints r e.val x.val
  compat₂ f e := A.faces r f.val e.val

def equiv : (cells p r).all.H₁ ≃ₗ[Coeff] (cells q r).all.H₁ :=
  (A.gauge r).equiv

def partEquiv (U : Set X) : (part p r U).H₁ ≃ₗ[Coeff] (part q r U).H₁ :=
  (A.partGauge r U).equiv

end
end WildKnot.Energy.PhaseChange
