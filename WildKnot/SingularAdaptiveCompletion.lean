module

public import WildKnot.SingularAdaptive
public import WildKnot.SingularRefinement
public import WildKnot.CutComparisonPathWeights

@[expose] public section

/-!
# Small simplices for completed chains

The finite operators have zero filtration loss. Extending them one column
at a time therefore gives actual operators on the Laurent completion.
-/

namespace WildKnot.Energy.Adaptive
noncomputable section
open PathBar Chains Set

variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) (r : ℕ)

theorem controlled : Controlled p r :=
  ⟨sd₁_good p r,sd₂_good p r,H₁_good p r⟩

theorem d_pack (y : C(Δ,X) →₀ Coeff) :
    (cells p r).d₂.linear (pack (wt₂ p r) y) = pack (wt₁ p r) (d p r y) :=
  extendOperator_pack (wt₂ p r) (wt₁ p r) (d p r)
    (fun f e h => (faces p r f e h).2) y

namespace Family
variable (A : Family X)

def edges : Operator (wt₁ p r) (wt₁ p r) 0 :=
  extendOperator _ _ (A.P (controlled p r)) (fun e a h => (A.P_good _ e a h).2)

def triangles : Operator (wt₂ p r) (wt₂ p r) 0 :=
  extendOperator _ _ (A.Q (controlled p r)) (fun f g h => (A.Q_good _ f g h).2)

def prisms : Operator (wt₁ p r) (wt₂ p r) 0 :=
  extendOperator _ _ (A.K (controlled p r)) (fun e g h => (A.K_good _ e g h).2)

theorem edges_pack (x : Arrow X →₀ Coeff) :
    (A.edges p r).linear (pack (wt₁ p r) x) = pack (wt₁ p r) (A.P (controlled p r) x) :=
  extendOperator_pack _ _ (A.P (controlled p r)) (fun e a h => (A.P_good _ e a h).2) x

theorem triangles_pack (y : C(Δ,X) →₀ Coeff) :
    (A.triangles p r).linear (pack (wt₂ p r) y) = pack (wt₂ p r) (A.Q (controlled p r) y) :=
  extendOperator_pack _ _ (A.Q (controlled p r)) (fun f g h => (A.Q_good _ f g h).2) y

theorem prisms_pack (x : Arrow X →₀ Coeff) :
    (A.prisms p r).linear (pack (wt₁ p r) x) = pack (wt₂ p r) (A.K (controlled p r) x) :=
  extendOperator_pack _ _ (A.K (controlled p r)) (fun e g h => (A.K_good _ e g h).2) x

theorem fixed (e : Arrow X) (he : A.Small (range e.p)) :
    (A.edges p r).linear (atom (wt₁ p r) e) = atom (wt₁ p r) e := by
  rw [← pack_single,A.edges_pack,A.P_fixed _ e he]

theorem move (e : Arrow X) :
    (show space (wt₁ p r) from (cells p r).d₂.linear ((A.prisms p r).linear (atom (wt₁ p r) e))) +
      (A.edges p r).linear (atom (wt₁ p r) e) = atom (wt₁ p r) e := by
  rw [← pack_single,A.prisms_pack,A.edges_pack,d_pack,← map_add,A.P_apply,add_sub_cancel]

theorem fill (f : C(Δ,X)) (hf : A.large (range f)) :
    (cells p r).d₂.linear ((A.triangles p r).linear (atom (wt₂ p r) f)) =
      (A.edges p r).linear ((cells p r).d₂.linear (atom (wt₂ p r) f)) := by
  rw [← pack_single,A.triangles_pack,d_pack,d_pack,A.edges_pack,A.Q_fill _ f hf]

def refinement (S L : (cells p r).Part)
    (h₀ : S.S₀ ⊆ L.S₀)
    (hs₁ : ∀ e : Arrow X, e ∈ S.S₁ ↔ A.Small (range e.p))
    (hs₂ : ∀ f : C(Δ,X), f ∈ S.S₂ ↔ A.Small (range f))
    (hl₁ : ∀ e : Arrow X, e ∈ L.S₁ ↔ A.large (range e.p))
    (hl₂ : ∀ f : C(Δ,X), f ∈ L.S₂ ↔ A.large (range f)) : S.Refinement L where
  sub₀ := h₀
  sub₁ := fun e he => (hl₁ e).mpr (A.inside ((hs₁ e).mp he))
  sub₂ := fun f hf => (hl₂ f).mpr (A.inside ((hs₂ f).mp hf))
  P := A.edges p r
  K := A.prisms p r
  Q := A.triangles p r
  small₁ e he a ha := (hs₁ a).mpr
    ((A.P_small (controlled p r) e ((hl₁ e).mp he) a ha).1)
  small₂ f _ g hg := (hs₂ g).mpr ((A.Q_good (controlled p r) f g hg).1)
  stays e _ f hf := (hl₂ f).mpr ((A.K_good (controlled p r) e f hf).1)
  fixes e he := A.fixed p r e ((hs₁ e).mp he)
  move e _ := A.move p r e
  fill f hf := A.fill p r f ((hl₂ f).mp hf)

end Family
end
end WildKnot.Energy.Adaptive
