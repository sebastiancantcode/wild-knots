module

public import WildKnot.Patch
public import WildKnot.BoundedPatch

@[expose] public section

/-!
# Isotopy comparison with bounded homology and bounded readouts

The compact pieces of the change-of-axis decomposition need only have
uniform bounds on first homology. Their chain groups may be infinite.
The comparison of interiors is an equivalence on first homology, for
example the one induced by a change of gauge.
-/

namespace WildKnot
open Module Filter Topology Set unitInterval TauCeti Chains
noncomputable section

/-- One Mayer–Vietoris decomposition for a change of axis. -/
structure BoundedAxisPiece (A : MV.Chain) (cost : ℕ) where
  D : Cells
  U : D.Part
  V : D.Part
  zero : Function.Surjective (U.inter V).complex.d₁
  finite_boundary : Module.Finite Coeff (U.inter V).H₁
  finite_exterior : Module.Finite Coeff U.H₁
  bound_boundary : finrank Coeff (U.inter V).H₁ ≤ cost
  bound_exterior : finrank Coeff U.H₁ ≤ cost
  whole : (U.union V).H₁ ≃ₗ[Coeff] A.H₁

theorem BoundedAxisPiece.segment {A : MV.Chain} {cost : ℕ} (P : BoundedAxisPiece A cost)
    (hf : Module.Finite Coeff A.H₁) :
    Presentation cost (finrank Coeff P.V.H₁) (finrank Coeff A.H₁) := by
  have : Module.Finite Coeff (P.U.inter P.V).H₁ := P.finite_boundary
  have : Module.Finite Coeff P.U.H₁ := P.finite_exterior
  have : Module.Finite Coeff (P.U.union P.V).H₁ := Module.Finite.equiv P.whole.symm
  rw [← P.whole.finrank_eq]
  exact ((P.U.short P.V).presentation P.zero P.bound_boundary P.bound_exterior).2

/-- Local bounded charts and compatibility of angular coordinates. -/
structure BoundedCompatible (X : System) : Prop where
  charts : ∀ K : Curves, IsEmbedding K → ∀ q, AngularAxis.valid K q → ∀ r, 0 < r →
    Nonempty (BoundedPatch (fun L => X L q r) K r)
  compare : ∀ (K : Curves), IsEmbedding K → ∀ q p, AngularAxis.valid K q →
    AngularAxis.valid K p → ∀ (s : BallFamily) (g : C(s.outer,ℝ)) (B : ℝ),
      range K ⊆ s.inner → s.outer ⊆ q.domain ∩ p.domain →
      (∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) →
      ∃ cost, ∀ r, 0 < r → ∃ (U : BoundedAxisPiece (X K q r) cost)
        (V : BoundedAxisPiece (X K p r) cost), Nonempty (U.V.H₁ ≃ₗ[Coeff] V.V.H₁)

namespace BoundedCompatible
variable {X : System} (h : BoundedCompatible X)

include h

theorem finite {K : Curves} (he : IsEmbedding K) {q : AngularAxis}
    (hv : AngularAxis.valid K q) {r : ℕ} (hr : 0 < r) : Module.Finite Coeff (X K q r).H₁ := by
  obtain ⟨P⟩ := h.charts K he q hv r hr
  exact P.finite he

theorem change {K : Curves} (he : IsEmbedding K) {q p : AngularAxis}
    (hq : AngularAxis.valid K q) (hp : AngularAxis.valid K p) :
    Close (fun n => finrank Coeff (X K q (n+1)).H₁)
      (fun n => finrank Coeff (X K p (n+1)).H₁) := by
  obtain ⟨s,g,B,hs,hd,hg⟩ := AngularAxis.common he hq hp
  obtain ⟨cost,hcost⟩ := h.compare K he q p hq hp s g B hs hd hg
  apply compare_axes cost
  intro n
  have hr := Nat.succ_pos n
  obtain ⟨U,V,⟨e⟩⟩ := hcost _ hr
  refine ⟨_,U.segment (h.finite he hq hr),?_⟩
  rw [e.finrank_eq]
  exact V.segment (h.finite he hp hr)

/-- Along an isotopy the ranks differ by a bounded amount, independently
of the positive exponent. -/
theorem invariance {K L : Curves} {q p : AngularAxis}
    (hq : AngularAxis.valid K q) (hp : AngularAxis.valid L p) (iso : Isotopic K L) :
    Close (fun n => finrank Coeff (X K q (n+1)).H₁)
      (fun n => finrank Coeff (X L p (n+1)).H₁) := by
  obtain ⟨F⟩ := isotopic_def.mp iso
  let f := F.toHomotopy.curry
  have emb (t : I) : IsEmbedding (f t) := F.isEmbedding_apply t
  have hz : f 0 = K := F.toHomotopy.curry_zero
  have ho : f 1 = L := F.toHomotopy.curry_one
  rw [← hz,← ho]
  refine interval_comparison (fun t => AngularAxis.valid (f t))
    (fun t a n => finrank Coeff (X (f t) a (n+1)).H₁) ?_
    (fun t _ _ ha hb => h.change (emb t) ha hb) ?_
    (hz ▸ hq : AngularAxis.valid (f 0) q) (ho ▸ hp : AngularAxis.valid (f 1) p)
  · intro t
    obtain ⟨a,ha⟩ := AngularAxis.cover _ (emb t)
    exact ⟨a,(f.continuous.tendsto t).eventually ha⟩
  · intro t a ha n
    obtain ⟨P⟩ := h.charts _ (emb t) a ha _ (Nat.succ_pos n)
    exact (P.along f emb t rfl).map BoundedModel.chart

end BoundedCompatible
end
end WildKnot
