import Quadrisecants.EndCollarFlat
import Quadrisecants.EndCollarLinks

/-!
# From finite containment and cut compactifications to flatness

The tests may be any compact sets whose complements have local charts
given by a finite link with a subcomplex deleted. In particular the
finite-generation proof has no regularity assumptions at the points
of the arc away from the cuts.

The geometric input at each scale is isolated in AdmitsCut. Its last
condition is the missing-boundary implication with spherical boundary
and one or two surviving planes. The other external implication in
the final theorem is the local criterion for tameness.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Wild Local
noncomputable section

variable {Y : Type*} [MetricSpace Y] {L J O M U : Set Y} {y : Y}

def TestPair (M C : Set Y) : Prop := ∀ z ∈ M, FaceCharts (M \ C) z

/-- A compact domain, an isolated retained part and normal charts at
its attachments. The compactification is requested only after proving
finite generation for all tests. -/
def AdmitsCut (K : Set Y) (p : Y) (U : Set Y) : Prop :=
  ∃ L J : Set Y, IsCompact L ∧ p ∈ interior L ∧ p ∈ J ∧ J ⊆ L ∩ K ∧
    J ⊆ U ∧ IsCompact ((L ∩ K) \ J) ∧
    (∀ y ∈ J \ interior L, NormalChart (L \ J) y (Ici 0)) ∧
    (FiniteEnds (L \ J) (TestPair (L \ J)) → SphericalEnd (L \ J))

variable {E : Type*} [MetricSpace E] {K : Set E} {j : E → Y}

/-- The finite-generation hypothesis for every locally triangulated
test follows from the original round-ball containment at points of K. -/
theorem Retained.finite_ends (R : Retained (j '' K) L J O y U)
    (emb : IsOpenEmbedding j) (h : ∀ x ∈ K, FiniteAt K x)
    (pc : ∀ x ∈ K, ∀ r : ℝ, 0 < r → IsPathConnected (ball x r \ K))
    (cuts : ∀ z ∈ J \ interior L, NormalChart (L \ J) z (Ici 0)) :
    FiniteEnds (L \ J) (TestPair (L \ J)) := by
  refine EndCharts.finite (L := L) ?_ R.compact sdiff_subset
  apply R.end_charts emb h pc
  intro C cm cc pair
  refine ⟨locally_of_faces (fun z hz => pair z hz.1),fun z hz => (pair z hz).charts,?_⟩
  intro z hz
  have miss : z ∉ C := fun hc => (cm hc).2 hz.1
  exact ((cuts z hz).sdiff cc.isClosed miss).charts (convex_Ici _) (show (0 : ℝ) ≤ 0 from le_rfl)

theorem AdmitsCut.hasEnd (cut : AdmitsCut (j '' K) y U)
    (emb : IsOpenEmbedding j) (op : IsOpen U)
    (h : ∀ x ∈ K, FiniteAt K x)
    (pc : ∀ x ∈ K, ∀ r : ℝ, 0 < r → IsPathConnected (ball x r \ K)) :
    HasEnd.{0} (j '' K) y (U \ j '' K) := by
  obtain ⟨L,J,cl,near,mem,jk,ju,discard,cuts,compactify⟩ := cut
  have R := retained_of_discarded cl near mem jk ju op discard
  exact R.of_model (compactify (R.finite_ends emb h pc cuts))

section Arc

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {f : ℝ → X} {a b : ℝ} {e : X → Y}

/-- The two endpoints are included in the local conclusion. -/
theorem local_of_cuts (hd : Module.finrank ℝ X = 3)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (emb : IsOpenEmbedding e)
    (regions : ∀ p ∈ f '' Icc a b, ¬ FlatAt (f '' Icc a b) p → FiniteAt (f '' Icc a b) p)
    (cuts : ∀ p ∈ f '' Icc a b, ∀ ε : ℝ, 0 < ε →
      AdmitsCut (e '' (f '' Icc a b)) (e p) (e '' ball p ε)) :
    ∀ p ∈ f '' Icc a b, LocalAbelian (f '' Icc a b) p := by
  have h : ∀ p ∈ f '' Icc a b, FiniteAt (f '' Icc a b) p := by
    intro p hp
    by_cases flat : FlatAt (f '' Icc a b) p
    · exact finiteAt_of_flat hd hp flat
    exact regions p hp flat
  have pc : ∀ p ∈ f '' Icc a b, ∀ r : ℝ, 0 < r →
      IsPathConnected (ball p r \ f '' Icc a b) :=
    fun p _ _ hr => Family.path_connected_sdiff hd isCompact_Icc hf hi isOpen_ball
      (convex_ball _ _).isPreconnected ⟨p,mem_ball_self hr⟩
  intro p hp
  apply local_of_embedded.{0} emb.isEmbedding
  intro ε hε
  rw [image_sdiff emb.injective]
  exact (cuts p hp ε hε).hasEnd emb (emb.isOpenMap _ isOpen_ball) h pc

theorem flat_of_cuts (hd : Module.finrank ℝ X = 3) (cannon : CannonCriterion X)
    (hab : a < b) (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (emb : IsOpenEmbedding e)
    (regions : ∀ p ∈ f '' Icc a b, ¬ FlatAt (f '' Icc a b) p → FiniteAt (f '' Icc a b) p)
    (cuts : ∀ p ∈ f '' Icc a b, ∀ ε : ℝ, 0 < ε →
      AdmitsCut (e '' (f '' Icc a b)) (e p) (e '' ball p ε)) :
    ∀ t ∈ Ioo a b, FlatAt (f '' Icc a b) (f t) :=
  cannon f a b hab hf hi (uniform_of_local (isCompact_Icc.image_of_continuousOn hf)
    (local_of_cuts hd hf hi emb regions cuts))

end Arc
end
end Quadrisecants.EndCollar
