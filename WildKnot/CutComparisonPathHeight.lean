module

public import WildKnot.CutComparisonPathEventual

@[expose] public section

/-!
# Transported minima on an affine subsimplex

The lift on a subsimplex differs from the restriction of the original lift
by the integral shift in the transport to its first vertex. This is precisely
the shift of valuation in the local coefficient. The inequality is uniform
over all affine reparametrizations, regardless of their mesh.
-/

namespace WildKnot.Energy.Adaptive
noncomputable section
open Set Chains.AngularChange
open WildKnot.Singular
open WildKnot.Singular.PathModel

variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) {m n : ℕ}

structure Profile (n : ℕ) where
  L : S X (n+1) → C(Δ (n+1),ℝ)
  lo : S X (n+1) → ℝ
  lifts : ∀ φ u, (L φ u : Angle) = (p (φ u)).1
  start : ∀ φ, L φ (vertex n) = height (p (φ (vertex n)))
  le : ∀ φ u, lo φ ≤ L φ u
  attain : ∀ φ, ∃ u, lo φ = L φ u

def line : Profile p 1 where
  L φ := (lift p (edge φ).p).toContinuousMap.comp interval.symm.toContinuousMap
  lo φ := edgeMin p (edge φ).p
  lifts φ u := by
    change (lift p (edge φ).p (interval.symm u) : Angle) = _
    rw [lifts]
    change (p (φ (interval (interval.symm u)))).1 = _
    rw [interval.apply_symm_apply]
  start φ := by
    change lift p (edge φ).p (interval.symm (vertex 1)) = _
    rw [vertex_interval,interval.symm_apply_apply,Path.source]
    rfl
  le φ u := edge_le p (edge φ).p (interval.symm u)
  attain φ := by
    obtain ⟨t,ht⟩ := min_attained (lift p (edge φ).p).toContinuousMap
    refine ⟨interval t,?_⟩
    change edgeMin p (edge φ).p = lift p (edge φ).p (interval.symm (interval t))
    rwa [interval.symm_apply_apply]

def sheet : Profile p 2 where
  L φ := (plane p (simplex φ)).comp triangle.symm.toContinuousMap
  lo φ := floor p (simplex φ)
  lifts φ u := by
    change (plane p (simplex φ) (triangle.symm u) : Angle) = _
    rw [plane_lift]
    change (p (φ (triangle (triangle.symm u)))).1 = _
    rw [triangle.apply_symm_apply]
  start φ := by
    change plane p (simplex φ) (triangle.symm (vertex 2)) = _
    rw [vertex_triangle,triangle.symm_apply_apply,plane_source]
    rfl
  le φ u := floor_le p (simplex φ) (triangle.symm u)
  attain φ := by
    let u := (PathBar.triangle_min (plane p (simplex φ))).choose
    refine ⟨triangle u,?_⟩
    change floor p (simplex φ) = plane p (simplex φ) (triangle.symm (triangle u))
    rw [triangle.symm_apply_apply]
    rfl

variable {p}

theorem shift (P : Profile p m) (φ : S X (m+1)) (u : Δ (m+1)) :
    P.L φ u = height (p (φ u)) +
      (turns ((segment (vertex m) u).map (p.comp φ).continuous) : ℝ) := by
  let γ := segment (vertex m) u
  let a : Path (height (p (φ (vertex m)))) (P.L φ u) :=
    ⟨(P.L φ).comp γ.toContinuousMap,by
      change P.L φ (γ 0) = _
      rw [Path.source,P.start],by
      change P.L φ (γ 1) = _
      rw [Path.target]⟩
  exact endpoint (γ.map (p.comp φ).continuous) a (fun t => P.lifts φ (γ t))

theorem minimum_shift (P : Profile p m) (Q : Profile p n) (φ : S X (m+1))
    (g : C(Δ (n+1),Δ (m+1))) :
    P.lo φ ≤ Q.lo (φ.comp g) +
      (turns ((segment (vertex m) (g (vertex n))).map (p.comp φ).continuous) : ℝ) := by
  obtain ⟨u,hu⟩ := Q.attain (φ.comp g)
  let γ := segment (vertex n) u
  let d := ((P.L φ).comp g - Q.L (φ.comp g)).comp γ.toContinuousMap
  have hd (t) : (d t : Angle) = 0 := by
    change ((P.L φ (g (γ t)) - Q.L (φ.comp g) (γ t) : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,P.lifts,Q.lifts,ContinuousMap.comp_apply,sub_self]
  obtain ⟨c,hc⟩ := period_exists d hd
  have he := (hc 1).trans (hc 0).symm
  change P.L φ (g (γ 1)) - Q.L (φ.comp g) (γ 1) =
    P.L φ (g (γ 0)) - Q.L (φ.comp g) (γ 0) at he
  rw [Path.target,Path.source,Q.start,ContinuousMap.comp_apply,shift P φ (g (vertex n)),
    add_sub_cancel_left] at he
  rw [hu,← he,add_sub_cancel]
  exact P.le φ _

end
end WildKnot.Energy.Adaptive
