module

public import WildKnot.SingularIterate

@[expose] public section

/-!
# Subdivision adapted to each simplex

The depth is chosen independently on each edge. For a triangle we first
correct its faces by the chosen prisms. This leaves a chain with small
boundary. We subdivide the corrected chain to a common depth and restore
its boundary using prisms, which now stay in members of the cover.
-/

namespace WildKnot.Energy.Adaptive
noncomputable section
open PathBar Set Filter Topology

variable {X : Type} [TopologicalSpace X]

structure Family (X : Type) [TopologicalSpace X] where
  U : Set X
  J : Type
  V : J → Set X
  sub : ∀ i, V i ⊆ U
  cover : ∀ x ∈ U, ∃ i, V i ∈ 𝓝[U] x

namespace Family
variable (A : Family X) {p : C(X,Target)} {r : ℕ} (c : Controlled p r)

def Small (S : Set X) : Prop := ∃ i, S ⊆ A.V i

theorem mono {S T : Set X} (h : S ⊆ T) (ht : A.Small T) : A.Small S := by
  obtain ⟨i,hi⟩ := ht
  exact ⟨i,h.trans hi⟩

theorem inside {S : Set X} (hs : A.Small S) : S ⊆ A.U := by
  obtain ⟨i,hi⟩ := hs
  exact hi.trans (A.sub i)

def large (S : Set X) := S ⊆ A.U

theorem large_mono {S T : Set X} (h : S ⊆ T) (ht : A.large T) : A.large S :=
  h.trans ht

include c in
theorem edge_exists (e : Arrow X) :
    ∃ y : C(Δ,X) →₀ Coeff,
      Good (wt₁ p r e) (wt₂ p r) (fun f => A.large (range f)) y ∧
      (A.Small (range e.p) → y = 0) ∧
      (A.large (range e.p) → Good (wt₁ p r e) (wt₁ p r) (fun a => A.Small (range a.p))
        (Finsupp.single e 1 - d p r y)) := by
  by_cases hs : A.Small (range e.p)
  · refine ⟨0,Good.zero,fun _ => rfl,fun _ => ?_⟩
    rw [map_zero,sub_zero]
    exact Good.single hs le_rfl
  by_cases hl : A.large (range e.p)
  · let x : Arrow X →₀ Coeff := Finsupp.single e 1
    have hx : Good (wt₁ p r e) (wt₁ p r) (fun a => A.large (range a.p)) x :=
      Good.single hl le_rfl
    obtain ⟨k,hk⟩ := (eventually₁ p r A.U A.J A.V A.cover x fun _ h => (hx _ h).1).exists
    refine ⟨telescope p r x k,c.telescope_good A.large_mono hx k,fun h => (hs h).elim,
      fun _ => ?_⟩
    change Good _ _ _ (x - d p r (telescope p r x k))
    rw [telescope_d,sub_sub_cancel]
    exact fun i hi => ⟨hk _ hi,(c.iterate₁ A.large_mono hx k i hi).2⟩
  exact ⟨0,Good.zero,fun _ => rfl,fun h => (hl h).elim⟩

def K : (Arrow X →₀ Coeff) →ₗ[Coeff] (C(Δ,X) →₀ Coeff) :=
  Finsupp.linearCombination Coeff (fun e => (A.edge_exists c e).choose)

def P : (Arrow X →₀ Coeff) →ₗ[Coeff] (Arrow X →₀ Coeff) :=
  LinearMap.id - (d p r).comp (A.K c)

theorem K_good (e : Arrow X) :
    Good (wt₁ p r e) (wt₂ p r) (fun f => A.large (range f)) (A.K c (Finsupp.single e 1)) := by
  rw [K,Finsupp.linearCombination_single,one_smul]
  exact (A.edge_exists c e).choose_spec.1

theorem P_apply (x : Arrow X →₀ Coeff) : A.P c x = x - d p r (A.K c x) := rfl

theorem P_fixed (e : Arrow X) (he : A.Small (range e.p)) :
    A.P c (Finsupp.single e 1) = Finsupp.single e 1 := by
  rw [P_apply,K,Finsupp.linearCombination_single,one_smul,
    (A.edge_exists c e).choose_spec.2.1 he,map_zero,sub_zero]

theorem P_small (e : Arrow X) (he : A.large (range e.p)) :
    Good (wt₁ p r e) (wt₁ p r) (fun a => A.Small (range a.p)) (A.P c (Finsupp.single e 1)) := by
  rw [P_apply,K,Finsupp.linearCombination_single,one_smul]
  exact (A.edge_exists c e).choose_spec.2.2 he

theorem P_good (e : Arrow X) :
    Good (wt₁ p r e) (wt₁ p r) (fun _ => True) (A.P c (Finsupp.single e 1)) := by
  rw [P_apply]
  exact (Good.single trivial le_rfl).sub ((A.K_good c e).map _ fun i _ =>
    (faces p r i).weaken fun _ _ => trivial)

theorem triangle_exists (f : C(Δ,X)) :
    ∃ z : C(Δ,X) →₀ Coeff,
      Good (wt₂ p r f) (wt₂ p r) (fun g => A.Small (range g)) z ∧
      (A.large (range f) → d p r z = A.P c (d p r (Finsupp.single f 1))) := by
  by_cases hf : A.large (range f)
  · let x : C(Δ,X) →₀ Coeff := Finsupp.single f 1
    let y := x - A.K c (d p r x)
    have hd : Good (wt₂ p r f) (wt₁ p r) (fun e => A.large (range e.p)) (d p r x) :=
      (faces p r f).weaken fun _ h => h.trans hf
    have hy : Good (wt₂ p r f) (wt₂ p r) (fun g => A.large (range g)) y :=
      (Good.single (P := fun g : C(Δ,X) => A.large (range g)) (i := f) (w := wt₂ p r) hf le_rfl).sub (hd.map _ fun e _ => A.K_good c e)
    have hdy : d p r y = A.P c (d p r x) := map_sub _ _ _
    have hz : Good (wt₂ p r f) (wt₁ p r) (fun e => A.Small (range e.p)) (d p r y) := by
      rw [hdy]
      exact hd.map _ (A.P_small c)
    obtain ⟨k,hk⟩ := (eventually₂ p r A.U A.J A.V A.cover y fun _ h => (hy _ h).1).exists
    refine ⟨(sd₂ p r)^[k] y + telescope p r (d p r y) k,Good.add ?_
      (c.telescope_good A.mono hz k),fun _ => ?_⟩
    · exact fun i hi => ⟨hk _ hi,(c.iterate₂ A.large_mono hy k i hi).2⟩
    · rw [map_add,iterate_d,telescope_d,add_sub_cancel,hdy]
  exact ⟨0,Good.zero,fun h => (hf h).elim⟩

def Q : (C(Δ,X) →₀ Coeff) →ₗ[Coeff] (C(Δ,X) →₀ Coeff) :=
  Finsupp.linearCombination Coeff (fun f => (A.triangle_exists c f).choose)

theorem Q_good (f : C(Δ,X)) :
    Good (wt₂ p r f) (wt₂ p r) (fun g => A.Small (range g)) (A.Q c (Finsupp.single f 1)) := by
  rw [Q,Finsupp.linearCombination_single,one_smul]
  exact (A.triangle_exists c f).choose_spec.1

theorem Q_fill (f : C(Δ,X)) (hf : A.large (range f)) :
    d p r (A.Q c (Finsupp.single f 1)) = A.P c (d p r (Finsupp.single f 1)) := by
  rw [Q,Finsupp.linearCombination_single,one_smul]
  exact (A.triangle_exists c f).choose_spec.2 hf

end Family
end
end WildKnot.Energy.Adaptive
