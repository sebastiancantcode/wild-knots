import Quadrisecants.LiftedSplitSupport

/-!
# Ordinary two-cycles in a subcomplex of a box

The exterior is an extra vertex of the dual graph. Multiplicities of
an ambient filling agree across any face absent from its boundary.
Consequently they vanish on every excluded cube connected to the
exterior by a walk crossing only excluded faces.
-/

namespace Quadrisecants.LiftedSplit.Chains
noncomputable section

variable {A B C F E K M R : Type*} [AddCommGroup M] [Ring R] [Module R M]

/-- The extra vertex denotes the unbounded component. -/
def value (y : K →₀ M) : Option K → M
  | .none => 0
  | .some k => y k

/-- A dual edge in the exterior of the selected faces. This condition
is independent of how the face is oriented. -/
def OutsideEdge (D : (K →₀ M) →ₗ[R] F →₀ M) (faces : A ↪ F)
    (v w : Option K) : Prop :=
  ∃ f ∉ Set.range faces, ∀ y, D y f = 0 → value y v = value y w

def OutsideConnected (D : (K →₀ M) →ₗ[R] F →₀ M)
    (faces : A ↪ F) (cubes : C ↪ K) : Prop :=
  ∀ k ∉ Set.range cubes, Relation.ReflTransGen (OutsideEdge D faces) (some k) none

theorem outside_edge_of_incidence {D : (K →₀ M) →ₗ[R] F →₀ M} {faces : A ↪ F}
    {v w : Option K} {f : F} (hf : f ∉ Set.range faces)
    (inc : ∀ y, D y f = value y v - value y w ∨ D y f = value y w - value y v) :
    OutsideEdge D faces v w := by
  refine ⟨f, hf, fun y hy => ?_⟩
  rcases inc y with h | h
  · exact sub_eq_zero.mp (h.symm.trans hy)
  · exact (sub_eq_zero.mp (h.symm.trans hy)).symm

/-- The finite box and the infinite grid both have paths to
vertices outside any prescribed finite support. -/
def Escapes (D : (K →₀ M) →ₗ[R] F →₀ M)
    (faces : A ↪ F) (cubes : C ↪ K) : Prop :=
  ∀ k ∉ Set.range cubes, ∀ s : Finset K, ∃ w : Option K,
    (∀ a ∈ s, w ≠ some a) ∧ Relation.ReflTransGen (OutsideEdge D faces) (some k) w

theorem OutsideConnected.escapes {D : (K →₀ M) →ₗ[R] F →₀ M}
    {faces : A ↪ F} {cubes : C ↪ K} (connected : OutsideConnected D faces cubes) :
    Escapes D faces cubes :=
  fun k hk _ => ⟨none, fun _ _ => by simp, connected k hk⟩

theorem filling_supported {D : (K →₀ M) →ₗ[R] F →₀ M}
    {faces : A ↪ F} {cubes : C ↪ K} (connected : Escapes D faces cubes)
    (x : A →₀ M) (y : K →₀ M) (h : D y = Finsupp.mapDomain faces x) :
    ∃ z : C →₀ M, Finsupp.mapDomain cubes z = y := by
  have constant {v w} (p : Relation.ReflTransGen (OutsideEdge D faces) v w) :
      value y v = value y w := by
    induction p with
    | refl => rfl
    | tail _ e ih =>
      obtain ⟨f,hf,inc⟩ := e
      refine ih.trans (inc y ?_)
      rw [h]
      exact by_contra fun hn => hf (Finsupp.mem_range_of_mapDomain_ne_zero hn)
  refine ⟨Finsupp.comapDomain cubes y cubes.injective.injOn,
    Finsupp.mapDomain_comapDomain cubes cubes.injective y ?_⟩
  intro k hk
  by_contra hn
  obtain ⟨w,hw,p⟩ := connected k hn y.support
  apply Finsupp.mem_support_iff.mp hk
  refine (constant p).trans ?_
  cases w with
  | none => rfl
  | some a => exact Finsupp.notMem_support_iff.mp fun ha => hw a ha rfl

/-- Restrict degree-two exactness of an ambient box along the inclusions
of faces and cubes. No condition on the ambient first homology is used. -/
theorem ordinary_subcomplex
    (d : (A →₀ M) →ₗ[R] B →₀ M) (e : (C →₀ M) →ₗ[R] A →₀ M)
    (D₂ : (F →₀ M) →ₗ[R] E →₀ M) (D₃ : (K →₀ M) →ₗ[R] F →₀ M)
    (faces : A ↪ F) (cubes : C ↪ K) (ambient : D₂.ker ≤ D₃.range)
    (cycles : ∀ x, d x = 0 → D₂ (Finsupp.mapDomain faces x) = 0)
    (inc : ∀ z, D₃ (Finsupp.mapDomain cubes z) = Finsupp.mapDomain faces (e z))
    (connected : Escapes D₃ faces cubes) :
    d.ker ≤ e.range := by
  intro x hx
  obtain ⟨y,hy⟩ := ambient (LinearMap.mem_ker.mpr (cycles x (LinearMap.mem_ker.mp hx)))
  obtain ⟨z,rfl⟩ := filling_supported connected x y hy
  exact ⟨z, Finsupp.mapDomain_injective faces.injective ((inc z).symm.trans hy)⟩

end
end Quadrisecants.LiftedSplit.Chains
