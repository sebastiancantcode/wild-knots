module

public import WildKnot.LocalCut
public import WildKnot.SubcomplexTransport
public import WildKnot.AngularAxis
public import WildKnot.MayerVertices
public import WildKnot.SubcomplexGauge

@[expose] public section

/-!
# Construct the local models and compare different angular coordinates

One neighborhood of a single embedded circle suffices at each exponent. The
finite matching condition is required separately for each finite list of cells.
Neither the size of the list nor the exponent needs a uniform neighborhood.
-/

namespace WildKnot

open Module Filter Topology Set unitInterval TauCeti Chains

noncomputable section

/-- All data at an individual knot in the common neighborhood. -/
structure Slice {m e : ℕ} (r : ℕ) (frame : Frame m)
    (j : Vec m →ₗ[Coeff] Vec e) (A : MV.Chain) where
  region : LocalCut r m
  fixed : region.Fixed frame
  attach : Attachment region A j

/-- The geometric compatibility needed locally on the space of embeddings.

In the 'matching' field the nearby triangulation need only recognize the
finitely many named columns of one triangulation. It may be chosen anew
each time, provided its projection in the common coordinates agrees.
-/
structure Patch (A : Curves → MV.Chain) (K : Curves) (r : ℕ) where
  domain : Set Curves
  near : domain ∈ 𝓝 K
  m : ℕ
  e : ℕ
  frame : Frame m
  j : Vec m →ₗ[Coeff] Vec e
  slice : ∀ L : Curves, L ∈ domain → IsEmbedding L → Slice r frame j (A L)
  matching : ∀ (L : Curves) hL emb v
      (S : Set (slice L hL emb).fixed.test.D.upper), S.Finite →
    ∀ᶠ L' in 𝓝 L, ∀ hL' emb',
      ∃ R : Slice r frame j (A L'),
        R.region.projection = (slice L' hL' emb').region.projection ∧
        Nonempty (TestComplex.Match (slice L hL emb).fixed.test R.fixed.test v S)

namespace Patch

variable {A : Curves → MV.Chain} {K : Curves} {r : ℕ} (P : Patch A K r)

include P in
theorem finite (hK : IsEmbedding K) : Module.Finite Coeff (A K).H₁ :=
  (P.slice K (mem_of_mem_nhds P.near) hK).attach.finite

/- This is where a neighborhood in the space of curves becomes a connected
patch of time. -/
include P in
theorem along (f : C(I,Curves)) (he : ∀ t, IsEmbedding (f t)) (t : I) (eq : f t = K) :
    Nonempty (LocalModel (fun u => finrank Coeff (A (f u)).H₁) t) := by
  subst K
  have hp := (f.continuous.tendsto t).eventually (show ∀ᶠ x in 𝓝 (f t), x ∈ P.domain from P.near)
  obtain ⟨a,b,_,hnear,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds hp
  let B := Icc a b
  let g : C(B,Curves) := ⟨fun x => f x.val, f.continuous.comp continuous_subtypeVal⟩
  let L (y : B) := P.slice (g y) (hsub y.property) (he _)
  refine ⟨⟨B,hnear,isPreconnected_Icc,P.m,P.e,P.j,fun y => (L y).region.projection,
    fun y => (L y).attach.coordinates,P.frame.loss,fun y => (L y).fixed.test,?_⟩⟩
  intro y v c hc d hd
  let S := Function.support (collect (L y).fixed.test.D.w c)
  have h := P.matching (g y) (hsub y.property) (he _) v S hc
  filter_upwards [(g.continuous.tendsto y).eventually h] with u hu
  obtain ⟨R,hp,⟨M⟩⟩ := hu (hsub u.property) (he _)
  obtain ⟨b,hb,hb'⟩ := M.transfer c Subset.rfl d hd
  change ∃ (T : TestComplex (L u).region.projection P.frame.loss) (z : Expanded T.D.w),
    T.readout z = (L y).fixed.test.readout c ∧
      T.z v - T.D.boundary z ∈ filtration T.D.v d
  have e : R.region.projection = (L u).region.projection := hp
  rw [← e]
  exact ⟨R.fixed.test,b,hb,hb'⟩

end Patch

/-- One cut when the angular function changes. The number of exterior edges
has a common bound over all exponents, whereas its coefficient system can vary. -/
structure AxisPiece (A : MV.Chain) (r cost : ℕ) where
  D : Cells
  U : D.Part
  V : D.Part
  finite : U.S₁.Finite
  bound : U.S₁.ncard ≤ cost
  boundary : MV.Graph r (U.inter V).complex
  connected : boundary.Connected
  loop : ∃ x a b, boundary.Walk x x a b ∧ b ≠ 0
  whole : (U.union V).H₁ ≃ₗ[Coeff] A.H₁

theorem AxisPiece.segment {A : MV.Chain} {r cost : ℕ} (P : AxisPiece A r cost)
    (hr : 0 < r) (hf : Module.Finite Coeff A.H₁) :
    Presentation cost (finrank Coeff P.V.H₁) (finrank Coeff A.H₁) := by
  obtain ⟨x,a,b,h,hb⟩ := P.loop
  exact (MV.AxisCut.ofGraph P.U P.V P.finite P.bound hr P.boundary P.connected h hb
    (P.whole.trans A.coords)).presentation.2

/-- A system of candidate complement complexes. Only its values for embedded
curves and valid angular functions at positive exponents are used. -/
abbrev System := Curves → AngularAxis → ℕ → MV.Chain

/-- The remaining inputs to invariance are local geometric constructions.
The comparison for two angular functions may use the bounded lift of their
difference on a compact neighborhood. -/
structure Compatible (X : System) : Prop where
  charts : ∀ K : Curves, IsEmbedding K → ∀ q, AngularAxis.valid K q → ∀ r, 0 < r →
    Nonempty (Patch (fun L => X L q r) K r)
  compare : ∀ (K : Curves), IsEmbedding K → ∀ q p, AngularAxis.valid K q →
    AngularAxis.valid K p → ∀ (s : BallFamily) (g : C(s.outer,ℝ)) (B : ℝ),
      range K ⊆ s.inner → s.outer ⊆ q.domain ∩ p.domain →
      (∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) →
      ∃ cost, ∀ r, 0 < r → ∃ (U : AxisPiece (X K q r) r cost)
        (V : AxisPiece (X K p r) r cost), Nonempty (U.V.Gauge V.V)

namespace Compatible
variable {X : System} (h : Compatible X)

include h in
theorem finite {K : Curves} (he : IsEmbedding K) {q : AngularAxis}
    (hv : AngularAxis.valid K q) {r : ℕ} (hr : 0 < r) : Module.Finite Coeff (X K q r).H₁ := by
  obtain ⟨P⟩ := h.charts K he q hv r hr
  exact P.finite he

/-- The ranks and the axis cover are now defined, and the hypotheses of
the abstract isotopy obstruction are proved. -/
def axes : AxisData AngularAxis where
  valid := AngularAxis.valid
  n K q k := finrank Coeff (X K q (k+1)).H₁
  cover := AngularAxis.cover
  common := by
    intro K he q p hq hp
    obtain ⟨s,g,B,hs,hd,hg⟩ := AngularAxis.common he hq hp
    obtain ⟨cost,hcost⟩ := h.compare K he q p hq hp s g B hs hd hg
    refine ⟨cost,fun n => ?_⟩
    have hr := Nat.succ_pos n
    obtain ⟨U,V,⟨e⟩⟩ := hcost _ hr
    refine ⟨_,U.segment hr (h.finite he hq hr),?_⟩
    rw [e.equiv.finrank_eq]
    exact V.segment hr (h.finite he hp hr)
  localModel := by
    intro K L F t q hv n
    obtain ⟨P⟩ := h.charts _ (F.isEmbedding_apply t) q hv _ (Nat.succ_pos n)
    exact P.along F.toHomotopy.curry (fun u => F.isEmbedding_apply u) t rfl

include h in
theorem invariance {K L : Curves} {q p : AngularAxis}
    (hq : AngularAxis.valid K q) (hp : AngularAxis.valid L p) (iso : Isotopic K L) :
    Close (fun n => finrank Coeff (X K q (n+1)).H₁)
      (fun n => finrank Coeff (X L p (n+1)).H₁) :=
  h.axes.invariance hq hp iso

end Compatible
end
end WildKnot
