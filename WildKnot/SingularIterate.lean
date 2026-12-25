module

public import WildKnot.CutComparisonPathEventual

@[expose] public section

/-!
# Weighted finite homotopies

On a finite chain the telescope from a chain to its iterated subdivision
uses finitely many prisms. The bound on the lowest energy is independent
of the number of iterations. The carrier can be any family of subsets.
-/

namespace WildKnot.Energy
noncomputable section
open PathBar HahnSeries Set

namespace Good
variable {ι κ : Type} {a : ℝ} {w : ι → ℝ} {v : κ → ℝ} {P : ι → Prop} {Q : κ → Prop}

theorem zero : Good a w P 0 := fun _ h => (h Finsupp.zero_apply).elim

theorem weaken {R : ι → Prop} {x : ι →₀ Coeff} (hx : Good a w P x)
    (h : ∀ i, P i → R i) : Good a w R x :=
  fun i hi => ⟨h _ (hx i hi).1,(hx i hi).2⟩

theorem scalar {b : ℝ} {c : Coeff} {x : ι →₀ Coeff} (hx : Good b w P x)
    (h : a ≤ b + (c.order : ℝ)) : Good a w P (c • x) := by
  intro i hi
  rw [Finsupp.smul_apply,smul_eq_mul] at hi ⊢
  obtain ⟨hc,hx'⟩ := mul_ne_zero_iff.mp hi
  rw [order_mul hc hx',Int.cast_add,add_comm (c.order : ℝ),← add_assoc]
  exact ⟨(hx i hx').1,h.trans (add_le_add_left (hx i hx').2 _)⟩

theorem sum {I : Type} {s : Finset I} {x : I → ι →₀ Coeff}
    (hx : ∀ i ∈ s, Good a w P (x i)) : Good a w P (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Good.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hx i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hx j (Finset.mem_insert_of_mem hj))

theorem map {x : ι →₀ Coeff} (hx : Good a w P x) (F : (ι →₀ Coeff) →ₗ[Coeff] (κ →₀ Coeff))
    (h : ∀ i, P i → Good (w i) v Q (F (Finsupp.single i 1))) : Good a v Q (F x) := by
  have hx' : x = ∑ i ∈ x.support, x i • Finsupp.single i (1 : Coeff) := by
    simpa only [Finsupp.smul_single_one,Finsupp.sum] using x.sum_single.symm
  conv_rhs => rw [hx',map_sum]
  apply Good.sum
  intro i hi
  rw [map_smul]
  obtain ⟨hP,hb⟩ := hx i (Finsupp.mem_support_iff.mp hi)
  exact (h i hP).scalar hb

end Good

namespace Adaptive
variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) (r : ℕ)

abbrev d : (C(Δ,X) →₀ Coeff) →ₗ[Coeff] (Arrow X →₀ Coeff) :=
  Total.faceBd p angleRoutes (character r)

/-- The only energy estimates used in the adaptive argument. -/
structure Controlled : Prop where
  edges : ∀ e, Good (wt₁ p r e) (wt₁ p r) (fun a => range a.p ⊆ range e.p)
    (sd₁ p r (Finsupp.single e 1))
  triangles : ∀ f, Good (wt₂ p r f) (wt₂ p r) (fun g => range g ⊆ range f)
    (sd₂ p r (Finsupp.single f 1))
  prism : ∀ e, Good (wt₁ p r e) (wt₂ p r) (fun f => range f ⊆ range e.p)
    (H₁ p r (Finsupp.single e 1))

def telescope (x : Arrow X →₀ Coeff) : ℕ → C(Δ,X) →₀ Coeff
  | 0 => 0
  | k+1 => telescope x k + H₁ p r ((sd₁ p r)^[k] x)

theorem telescope_d (x : Arrow X →₀ Coeff) (k : ℕ) :
    d p r (telescope p r x k) = x - (sd₁ p r)^[k] x := by
  induction k with
  | zero => rw [telescope,map_zero,Function.iterate_zero_apply,sub_self]
  | succ k ih =>
    rw [telescope,map_add,ih,Function.iterate_succ_apply']
    unfold d
    rw [prism,sub_add_sub_cancel]

theorem iterate_d (y : C(Δ,X) →₀ Coeff) (k : ℕ) :
    d p r ((sd₂ p r)^[k] y) = (sd₁ p r)^[k] (d p r y) :=
  (show Function.Semiconj (d p r) (sd₂ p r) (sd₁ p r) from chain p r).iterate_right k y

namespace Controlled
variable {p r} (C : Controlled p r) {a : ℝ} {P : Set X → Prop}
  (hP : ∀ {A B : Set X}, A ⊆ B → P B → P A)
include C hP

theorem iterate₁ {x : Arrow X →₀ Coeff} (hx : Good a (wt₁ p r) (fun e => P (range e.p)) x)
    (k : ℕ) : Good a (wt₁ p r) (fun e => P (range e.p)) ((sd₁ p r)^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map _ fun e he => (C.edges e).weaken fun _ hs => hP hs he

theorem iterate₂ {x : C(Δ,X) →₀ Coeff} (hx : Good a (wt₂ p r) (fun f => P (range f)) x)
    (k : ℕ) : Good a (wt₂ p r) (fun f => P (range f)) ((sd₂ p r)^[k] x) := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.map _ fun f hf => (C.triangles f).weaken fun _ hs => hP hs hf

theorem telescope_good {x : Arrow X →₀ Coeff} (hx : Good a (wt₁ p r) (fun e => P (range e.p)) x)
    (k : ℕ) : Good a (wt₂ p r) (fun f => P (range f)) (telescope p r x k) := by
  induction k with
  | zero => exact Good.zero
  | succ k ih =>
    rw [telescope]
    exact ih.add ((C.iterate₁ hP hx k).map _ fun e he =>
      (C.prism e).weaken fun _ hs => hP hs he)

end Controlled
end Adaptive
end
end WildKnot.Energy
