import Quadrisecants.EndCollarSphere
import Quadrisecants.FiniteCoverCompact
import Quadrisecants.FirstExit

/-!
# The compactification step for the retained arc

The external three-manifold implication is kept explicit. Its input
tests complements of the chosen compact submanifolds at every possible
basepoint. Its output includes the boundary sphere and collar, and the
one or two planes on the surviving boundary. No description of a
complement of disks is required.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Trace Wild Local unitInterval
noncomputable section

abbrev BoundarySphere := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

variable {Y : Type*} [MetricSpace Y] {K L J M O U : Set Y} {p : Y}

/-- A missing-boundary model in coordinates on its boundary sphere. -/
def SphericalEnd (M : Set Y) : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : CompactSpace N) (_ : T2Space N)
    (Λ : Set N) (c : C(BoundarySphere × I,N)) (n : ℕ) (d : Fin n → ℂ → BoundarySphere),
    Nonempty (↥Λᶜ ≃ₜ ↥M) ∧ Function.Injective c ∧ Λ ⊆ interior (range c) ∧
    (∀ q : BoundarySphere × I, 0 < q.2 → c q ∉ Λ) ∧
    (∀ i, IsOpenEmbedding (d i)) ∧
    Pairwise (fun i j => Disjoint (range (d i)) (range (d j))) ∧
    (n = 1 ∨ n = 2) ∧ (∀ z, c (z,0) ∉ Λ ↔ z ∈ ⋃ i, range (d i))

theorem Retained.of_model (R : Retained K L J O p U) (model : SphericalEnd (L \ J)) :
    HasEnd.{0} K p (U \ K) := by
  obtain ⟨N,_,_,_,Λ,c,n,d,⟨e⟩,inj,near,free,op,sep,hn,cov⟩ := model
  have two : ∃ i j : Fin n, ∀ k, k = i ∨ k = j := by
    rcases hn with rfl|rfl
    · exact ⟨0,0,fun k => Or.inl (Subsingleton.elim _ _)⟩
    exact ⟨0,1,fun k => by omega⟩
  exact R.of_sphere e inj near free (Face.sphere_puncture finrank_euclideanSpace_fin)
    op sep two cov

/-- The predicate selects the compact submanifolds to be tested. -/
def FiniteEnds (M : Set Y) (test : Set Y → Prop) : Prop :=
  ∀ C ⊆ M, IsCompact C → test C → ∀ x : ↥(M \ C), Group.FG (FundamentalGroup ↥(M \ C) x)

/-- The ambient neighborhoods are relative to the compact space L.
Their inverse images in each test complement need not be connected. -/
def EndCharts (L M : Set Y) (test : Set Y → Prop) : Prop :=
  ∀ C ⊆ M, IsCompact C → test C →
    LocallyPathConnectedSpace ↥(M \ C) ∧
    (∀ y ∈ L, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧
      FiniteCover.Small ((Subtype.val : ↥(M \ C) → Y) ⁻¹' V)) ∧
    (∀ y ∈ L, ∀ ε : ℝ, 0 < ε → ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ W ⊆ ball y ε ∧
      Finite (ZerothHomotopy ↥((Subtype.val : ↥(M \ C) → Y) ⁻¹' W)))

theorem EndCharts.finite {test : Set Y → Prop} (h : EndCharts L M test)
    (compact : IsCompact L) (sub : M ⊆ L) : FiniteEnds M test := by
  intro C cm cc tc x
  obtain ⟨loc,small,fin⟩ := h C cm cc tc
  let _ := isCompact_iff_compactSpace.mp compact
  let f := ContinuousMap.inclusion (show M \ C ⊆ L from sdiff_subset.trans sub)
  refine FiniteCover.fg_of_compact x f f.continuous ?_ ?_
  · intro y
    obtain ⟨V,op,hy,hV⟩ := small y y.property
    exact ⟨Subtype.val ⁻¹' V,op.preimage continuous_subtype_val,hy,hV⟩
  · intro y ε hε
    obtain ⟨W,op,hy,s,hW⟩ := fin y y.property ε hε
    exact ⟨Subtype.val ⁻¹' W,op.preimage continuous_subtype_val,hy,
      fun _ hz => s hz,hW⟩

/-- The relative neighborhood may be chosen by excluding the discarded
parts of the arc. -/
theorem retained_of_discarded (cl : IsCompact L) (hp : p ∈ interior L) (pj : p ∈ J)
    (jk : J ⊆ L ∩ K) (ju : J ⊆ U) (ou : IsOpen U) (discard : IsCompact ((L ∩ K) \ J)) :
    Retained K L J ((L ∩ U) \ ((L ∩ K) \ J)) p U := by
  refine ⟨cl,hp,pj,?_,?_,fun _ h => h.1.2⟩
  · rw [preimage_sdiff,preimage_inter,
      show (Subtype.val : L → Y) ⁻¹' L = univ from eq_univ_of_forall fun x => x.property,
      univ_inter]
    exact (ou.preimage continuous_subtype_val).sdiff
      (discard.isClosed.preimage continuous_subtype_val)
  · ext y
    constructor
    · exact fun h => by_contra fun n => h.1.2 ⟨⟨h.1.1.1,h.2⟩,n⟩
    exact fun h => ⟨⟨⟨(jk h).1,ju h⟩,fun g => g.2 h⟩,(jk h).2⟩

theorem Retained.of_end_charts {test : Set Y → Prop}
    (R : Retained K L J O p U) (h : EndCharts L (L \ J) test)
    (compactify : FiniteEnds (L \ J) test → SphericalEnd (L \ J)) :
    HasEnd.{0} K p (U \ K) :=
  R.of_model (compactify (h.finite R.compact sdiff_subset))

end
end Quadrisecants.EndCollar
