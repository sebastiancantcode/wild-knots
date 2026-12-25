module

public import WildKnot.GraphInclusion
public import WildKnot.CutComparisonPathHeight
public import WildKnot.SingularAdaptiveCompletion

@[expose] public section

/-!
# Downstairs labels for the narrow orbit complex

The labels retain a normalized lift of every small singular simplex.
This description is independent of path choices for local coefficients.
-/

namespace WildKnot.Cut.GraphBridge
noncomputable section
open Set Topology WildKnot.Singular.PathModel
variable {η : ℝ} {n : ℕ} {L : Data η}

theorem not_full (σ : Singular.Simplex Orbit.E (n+1)) : ¬ InGraph L.full σ := by
  intro h
  obtain ⟨p,hp,_⟩ := h (vertex n).val (vertex n).property
  exact hp.elim

def sidePair (i : Index L.full (n+2)) (k : Fin (n+2)) : Index L.full (n+1) × ℤ :=
  encode (i.property.1.face k) (not_full _)

def side (i : Index L.full (n+2)) (k : Fin (n+2)) : Index L.full (n+1) :=
  (sidePair i k).1

theorem side_shift (i : Index L.full (n+2)) (k : Fin (n+2)) :
    Orbit.shift (sidePair i k).2 (side i k).val = i.val.face k :=
  decode_encode _ _

structure Labels (L : Data η) (X : Type) [TopologicalSpace X] (p : C(X,Energy.Target)) where
  base {n : ℕ} : Index L.full (n+1) → S X (n+1)
  injective : ∀ n, Function.Injective (base (n:=n))
  phase : ∀ n i u, (p (base (n:=n) i u)).2 = L.phase (i.val.val u.val)
  height : ∀ n i u, (p (base (n:=n) i u)).1 = ((i.val.val u.val).1 : Angle)
  face : ∀ n i k, base (side (n:=n) i k) = WildKnot.Singular.PathModel.face (base i) k
  small : Set X → Prop
  small_iff : ∀ n (φ : S X (n+1)), small (Set.range φ) ↔ φ ∈ Set.range base
  mono : ∀ {S T}, S ⊆ T → small T → small S
  near : ∀ x : X, ∃ U ∈ 𝓝 x, small U

end
end WildKnot.Cut.GraphBridge
