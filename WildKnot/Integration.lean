module

public import WildKnot.TubeLiftPatternRoutes
public import WildKnot.RotationTorus
public import WildKnot.SubcomplexGaugeSimplex

@[expose] public section

/-!
# A specific embedded circle and the conditional obstruction for that circle

The first three results about the limiting circle are independent of any
complement calculation. The last results separate the remaining geometric
inputs from the algebraic and topological deductions made from them.
-/

namespace WildKnot
open Topology Set Chains Module TubeLift TauCeti
noncomputable section

/-- Data for local comparison using a matching of actual simplex frames.
The bounded chain isomorphism will be constructed from these data. -/
structure Atlas (X : System) : Prop where
  charts : ∀ K : Curves, IsEmbedding K → ∀ q, AngularAxis.valid K q → ∀ r, 0 < r →
    Nonempty (Patch (fun L => X L q r) K r)
  overlap : ∀ K : Curves, IsEmbedding K → ∀ q p, AngularAxis.valid K q →
    AngularAxis.valid K p → ∀ (s : BallFamily) (G : AngularChange s.outer),
      range K ⊆ s.inner → s.outer ⊆ q.domain ∩ p.domain →
      (∀ y, G.q y = q.angle y) → (∀ y, G.p y = p.angle y) →
      ∃ cost, ∀ r, 0 < r → ∃ (U : AxisPiece (X K q r) r cost)
        (V : AxisPiece (X K p r) r cost), Nonempty (G.Matching r U.V V.V)

variable {X : System}

theorem Atlas.compatible (a : Atlas X) : Compatible X where
  charts := a.charts
  compare := by
    intro K he q p hq hp s g B hK hs hg
    let G : AngularChange s.outer :=
      ⟨fun y => q.angle y, fun y => p.angle y, g, B, fun y => (hg y).1, fun y => (hg y).2⟩
    obtain ⟨cost,h⟩ := a.overlap K he q p hq hp s G hK hs (fun _ => rfl) (fun _ => rfl)
    refine ⟨cost,fun r hr => ?_⟩
    obtain ⟨U,V,⟨M⟩⟩ := h r hr
    exact ⟨U,V,⟨M.gauge⟩⟩

namespace Clasp

/-- One limit and its witnessing sequence of nested solid tori. -/
structure Candidate (θ : ℕ → Framing) where
  stages : ℕ → Stage
  knot : Curves
  embedding : IsEmbedding knot
  branch : (construction θ).Branch stages knot

/-- Choose just one such limit, independently of the proposed invariant. -/
def limitKnot (θ : ℕ → Framing) : Candidate θ := by
  apply Classical.choice
  obtain ⟨u,K,he,hb⟩ := embedded θ
  exact ⟨⟨u,K,he,hb⟩⟩

variable {θ : ℕ → Framing} (C : Candidate θ)

theorem Candidate.winds (i : ℕ) : Winds (C.stages i) C.knot :=
  limit_winds (P := tube) (θ := θ) C.branch i

theorem Candidate.valid : AngularAxis.valid C.knot AngularAxis.standard :=
  AngularAxis.branch C.branch

theorem Candidate.homotopy :
    roundCircle.HomotopicWith C.knot (fun L => range L ⊆ start.inner) :=
  initial_homotopic (P := tube) (θ := θ) C.branch

/-- Only compare the finite blocks along this particular branch. -/
def Candidate.Cuts (P : Presentation) (X : System) : Prop :=
  ∀ i r : ℕ, [NeZero r] → (C.stages (i+1)).degree = r →
    Nonempty (Layers P (X C.knot AngularAxis.standard r) (i+1) r)

variable {P : Presentation}

theorem Candidate.lower (h : Compatible X) (cuts : C.Cuts P X) (i : ℕ) :
    i + 1 ≤ finrank Coeff (X C.knot AngularAxis.standard (C.stages (i+1)).degree).H₁ := by
  let r := (C.stages (i+1)).degree
  have hr : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (C.branch.degrees (Nat.lt_succ_self i))
  let : NeZero r := ⟨hr.ne'⟩
  let : Module.Finite Coeff (X C.knot AngularAxis.standard r).H₁ :=
    h.finite C.embedding C.valid hr
  obtain ⟨B⟩ := cuts i r rfl
  exact B.lower

/-- Conditional theorem for the given limit. The target parametrization
can be arbitrary, including one with the opposite orientation. -/
theorem Candidate.nonisotopic (h : Compatible X) (cuts : C.Cuts P X)
    (std : Standard.SingularComparison X) (L : Curves) (hr : range L = range roundCircle) :
    ¬ Isotopic C.knot L := by
  intro iso
  obtain ⟨p,hp,hz⟩ := (std.model h).zero iso.isEmbedding_right hr
  obtain ⟨b,hb⟩ := h.axes.invariance C.valid hp iso
  let r := (C.stages (b+1)).degree
  have hpos : 0 < r := lt_of_le_of_lt (Nat.zero_le _) (C.branch.degrees (Nat.lt_succ_self b))
  have hi := (hb (r-1)).1
  rw [hz,zero_add] at hi
  change finrank Coeff (X C.knot AngularAxis.standard (r-1+1)).H₁ ≤ b at hi
  rw [Nat.sub_add_cancel hpos] at hi
  exact Nat.not_succ_le_self b ((C.lower h cuts b).trans hi)

/-- The group identification, the local complement models, the finite
cuts and the comparison at the smooth endpoint are still hypotheses. -/
theorem conditional (θ : ℕ → Framing) {b : Complement} (e : Fox.Link ≃* PathBar.Loops b)
    (a : Atlas X) (cuts : (limitKnot θ).Cuts (presentationOfIso e) X)
    (std : Standard.SingularComparison X) : ImageGoal :=
  ⟨_,(limitKnot θ).embedding,(limitKnot θ).nonisotopic a.compatible cuts std⟩

end Clasp
end
end WildKnot
