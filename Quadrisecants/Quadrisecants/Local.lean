import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Separation.Basic

/-!
# From local quadrisecants to infinitely many quadrisecants

The geometric input is `HasLocalQuad` at a single point. The counting
argument works in any real vector space with a T₁ topology, in particular
in Euclidean three-space. The topology need not interact with the algebra.
-/

namespace Quadrisecants.Local

open Set AffineSubspace
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- An unordered four-point subset of `K` on one affine line. Counting the
set itself excludes repeated vertices and ignores permutations. The line
may meet `K` at other points. -/
def marked (K : Set E) : Set (Set E) :=
  {Q | Q ⊆ K ∧ Q.ncard = 4 ∧ Collinear ℝ Q}

/-- Supporting lines as affine subspaces, so different choices of two
points on the same line describe the same element. -/
def supportingLines (K : Set E) : Set (AffineSubspace ℝ E) :=
  affineSpan ℝ '' marked K

variable {K Q : Set E} {p : E}

/-- The span of a marked set really is the line through two distinct
vertices. -/
theorem support_eq_line (hQ : Q ∈ marked K) :
    ∃ a ∈ Q, ∃ b ∈ Q, a ≠ b ∧ affineSpan ℝ Q = line[ℝ, a, b] := by
  have h : 1 < Q.ncard := by rw [hQ.2.1]; decide
  obtain ⟨a, ha, b, hb, hab⟩ := (one_lt_ncard_iff_nontrivial_and_finite.mp h).1
  exact ⟨a, ha, b, hb, hab, (hQ.2.2.affineSpan_eq_of_ne ha hb hab).symm⟩

/-- Finitely many lines with finite incidence could support only finitely
many marked sets, since each set belongs to the powerset of its line's
intersection with `K`. -/
theorem infinite_supportingLines_of_infinite_marked (h : (marked K).Infinite)
    (hfin : ∀ a b : E, a ≠ b → (K ∩ (line[ℝ, a, b] : Set E)).Finite) :
    (supportingLines K).Infinite := by
  intro hlines
  have hfamily : (⋃ L ∈ supportingLines K, 𝒫 (K ∩ (L : Set E))).Finite := by
    apply hlines.biUnion
    rintro L ⟨Q, hQ, rfl⟩
    obtain ⟨a, _, b, _, hab, he⟩ := support_eq_line hQ
    rw [he]
    exact (hfin a b hab).powerset
  apply h
  refine hfamily.subset ?_
  intro Q hQ
  refine mem_biUnion ⟨Q, hQ, rfl⟩ ?_
  exact fun _ hx => ⟨hQ.1 hx, subset_affineSpan ℝ Q hx⟩

section Neighborhoods

variable [TopologicalSpace E]

/-- Every neighborhood of `p` contains some marked set. The four points
need not include `p`. -/
def HasLocalQuad (K : Set E) (p : E) : Prop :=
  ∀ U ∈ 𝓝 p, ∃ Q ∈ marked K, Q ⊆ U

/-- Continuity converts the hypothesis on short pieces of a curve into
the ambient neighborhood hypothesis. Taking `I` to be a closed interval
also gives one-sided pieces at its endpoints. -/
theorem hasLocalQuad_of_parametric_balls {I : Type*} [MetricSpace I]
    {γ : I → E} {t : I} (hc : ContinuousAt γ t) (hK : range γ ⊆ K)
    (h : ∀ δ : ℝ, 0 < δ → (marked (γ '' Metric.ball t δ)).Nonempty) :
    HasLocalQuad K (γ t) := by
  intro U hU
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds hU)
  obtain ⟨Q, hQ⟩ := h δ hδ
  refine ⟨Q, ⟨?_, hQ.2⟩, ?_⟩
  · intro x hx
    obtain ⟨s, _, rfl⟩ := hQ.1 hx
    exact hK (mem_range_self s)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := hQ.1 hx
    exact hball hs

variable [T1Space E]

/-- Excluding the finitely many old vertices other than `p` would leave a
neighborhood in which an old marked set has at most one vertex. -/
theorem infinite_marked (h : HasLocalQuad K p) : (marked K).Infinite := by
  intro hf
  have hv : (⋃₀ marked K).Finite :=
    hf.sUnion fun _ hQ => finite_of_ncard_ne_zero (by rw [hQ.2.1]; decide)
  have hu : ((⋃₀ marked K) \ {p})ᶜ ∈ 𝓝 p :=
    hv.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨Q, hQ, hsub⟩ := h _ hu
  obtain ⟨x, hx, hxp⟩ := exists_ne_of_one_lt_ncard (s := Q) (by rw [hQ.2.1]; decide) p
  exact hsub hx ⟨mem_sUnion.mpr ⟨Q, hQ, hx⟩, hxp⟩

/-- Local existence implies infinitely many distinct supporting lines
when every affine line meets `K` in a finite set. -/
theorem infinite_supportingLines (h : HasLocalQuad K p)
    (hfin : ∀ a b : E, a ≠ b → (K ∩ (line[ℝ, a, b] : Set E)).Finite) :
    (supportingLines K).Infinite :=
  infinite_supportingLines_of_infinite_marked (infinite_marked h) hfin

end Neighborhoods

/-- In a metric space it suffices to find a marked set in each open ball. -/
theorem hasLocalQuad_iff_ball [MetricSpace E] :
    HasLocalQuad K p ↔ ∀ ε : ℝ, 0 < ε → ∃ Q ∈ marked K, Q ⊆ Metric.ball p ε := by
  constructor
  · exact fun h _ hε => h _ (Metric.ball_mem_nhds p hε)
  · intro h U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨Q, hQ, hsub⟩ := h ε hε
    exact ⟨Q, hQ, hsub.trans hball⟩

end Quadrisecants.Local
