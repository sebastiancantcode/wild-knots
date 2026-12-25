module

public import WildKnot.BoundedCompatible
public import WildKnot.BoundedMayer

@[expose] public section

/-!
# Isotopy comparison with a finite-dimensional overlap

This version allows nonzero zeroth homology on the overlap of the
change-of-axis cut. Its dimension contributes to the error bound along
with the first homologies of the overlap and the exterior.
-/

namespace WildKnot
open Module Filter Topology Set unitInterval TauCeti Chains
noncomputable section

/-- One Mayer–Vietoris decomposition for a change of axis. -/
structure FiniteAxisPiece (A : MV.Chain) (cost : ℕ) where
  D : Cells
  U : D.Part
  V : D.Part
  finite_zero : Module.Finite Coeff (U.inter V).complex.H₀
  bound_zero : finrank Coeff (U.inter V).complex.H₀ ≤ cost
  finite_boundary : Module.Finite Coeff (U.inter V).H₁
  finite_exterior : Module.Finite Coeff U.H₁
  bound_boundary : finrank Coeff (U.inter V).H₁ ≤ cost
  bound_exterior : finrank Coeff U.H₁ ≤ cost
  whole : (U.union V).H₁ ≃ₗ[Coeff] A.H₁

theorem FiniteAxisPiece.bounds {A : MV.Chain} {cost : ℕ} (P : FiniteAxisPiece A cost)
    (hf : Module.Finite Coeff A.H₁) :
    finrank Coeff P.V.H₁ ≤ finrank Coeff A.H₁ + cost ∧
    finrank Coeff A.H₁ ≤ finrank Coeff P.V.H₁ + 2 * cost := by
  have : Module.Finite Coeff (P.U.inter P.V).complex.H₀ := P.finite_zero
  have : Module.Finite Coeff (P.U.inter P.V).H₁ := P.finite_boundary
  have : Module.Finite Coeff P.U.H₁ := P.finite_exterior
  have : Module.Finite Coeff (P.U.union P.V).H₁ := Module.Finite.equiv P.whole.symm
  obtain ⟨h,h₁,h₂⟩ := (P.U.short P.V).rank_bounds
  let e := P.U.complex.prodEquiv P.V.complex
  have : Module.Finite Coeff (P.U.H₁ × P.V.H₁) := Module.Finite.equiv e
  have : Module.Finite Coeff P.V.H₁ := Module.Finite.of_surjective
    (LinearMap.snd Coeff P.U.H₁ P.V.H₁) (fun x => ⟨(0,x),rfl⟩)
  rw [e.finrank_eq,finrank_prod,P.whole.finrank_eq] at h₁ h₂
  have ha := P.bound_zero
  have hb := P.bound_boundary
  have hc := P.bound_exterior
  unfold Cells.Part.H₁ at hb hc ⊢
  omega

/-- A family of bounded local charts with finite change-of-axis cuts. -/
structure FiniteCompatible (X : System) : Prop where
  charts : ∀ K : Curves, IsEmbedding K → ∀ q, AngularAxis.valid K q → ∀ r, 0 < r →
    Nonempty (BoundedPatch (fun L => X L q r) K r)
  compare : ∀ (K : Curves), IsEmbedding K → ∀ q p, AngularAxis.valid K q →
    AngularAxis.valid K p → ∀ (s : BallFamily) (g : C(s.outer,ℝ)) (B : ℝ),
      range K ⊆ s.inner → s.outer ⊆ q.domain ∩ p.domain →
      (∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) →
      ∃ cost, ∀ r, 0 < r → ∃ (U : FiniteAxisPiece (X K q r) cost)
        (V : FiniteAxisPiece (X K p r) cost), Nonempty (U.V.H₁ ≃ₗ[Coeff] V.V.H₁)

namespace FiniteCompatible
variable {X : System} (h : FiniteCompatible X)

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
  refine ⟨3*cost,fun n => ?_⟩
  have hr := Nat.succ_pos n
  obtain ⟨U,V,⟨e⟩⟩ := hcost _ hr
  obtain ⟨hu,hu'⟩ := U.bounds (h.finite he hq hr)
  obtain ⟨hv,hv'⟩ := V.bounds (h.finite he hp hr)
  rw [e.finrank_eq] at hu hu'
  dsimp only [Nat.succ_eq_add_one] at hu hu' hv hv' ⊢
  omega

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

end FiniteCompatible
end
end WildKnot
