import Quadrisecants.Route
import Mathlib.Topology.Algebra.Affine
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Drawing the crossing walk by chords

Each mixed face determines a single unordered pair of crossing edges.
The interior of its chord is in the face region. The only possible
intersections of distinct chords are therefore shared midpoints.
An injective chart on the union of the closed chords preserves this fact.
-/

noncomputable section
namespace Quadrisecants.Chords

open Set Crossings

variable {P F X : Type*} [MetricSpace X] {M : Mesh P F} {p : X}

/-- A triangle containing two different mixed edges has no third mixed edge. -/
theorem pair_unique {u v w z : Vert M} {k : F} (huv : u ≠ v) (hwz : w ≠ z)
    (hu : u.val ⊆ M.face k) (hv : v.val ⊆ M.face k)
    (hw : w.val ⊆ M.face k) (hz : z.val ⊆ M.face k) :
    ({u,v} : Set (Vert M)) = {w,z} := by
  by_cases huw : u = w
  · subst w
    rw [(next_in M hu).unique ⟨huv,hv⟩ ⟨hwz,hz⟩]
  have hvw : v = w := (next_in M hu).unique ⟨huv,hv⟩ ⟨huw,hw⟩
  subst w
  have huz : u = z := (next_in M hv).unique ⟨huv.symm,hu⟩ ⟨hwz,hz⟩
  rw [huz,pair_comm]

/-- The planar and metric data for drawing chords in a chart.
Only the closed chords need to lie in the chart domain `S`. -/
structure Layout (M : Mesh P F) (p : X) where
  mid : Vert M → ℝ × ℝ
  mid_inj : Function.Injective mid
  region : F → Set (ℝ × ℝ)
  disjoint : Pairwise (fun i j => Disjoint (region i) (region j))
  off_mid : ∀ u k, mid u ∉ region k
  inside : ∀ {u v : Vert M} {k}, u ≠ v → u.val ⊆ M.face k → v.val ⊆ M.face k →
    ∀ t ∈ Ioo (0 : ℝ) 1, AffineMap.lineMap (mid u) (mid v) t ∈ region k
  S : Set (ℝ × ℝ)
  φ : ℝ × ℝ → X
  cont : ContinuousOn φ S
  inj : InjOn φ S
  avoids : ∀ x ∈ S, φ x ≠ p
  segment : ∀ {u v}, R M u v →
    ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (mid u) (mid v) t ∈ S
  far : ∀ ε : ℝ, 0 < ε →
    {u | ∃ v, R M u v ∧ ∃ t ∈ Icc (0 : ℝ) 1,
      ε ≤ dist p (φ (AffineMap.lineMap (mid u) (mid v) t))}.Finite

variable (L : Layout M p)

private lemma location {u v : Vert M} {k : F} (huv : u ≠ v)
    (hu : u.val ⊆ M.face k) (hv : v.val ⊆ M.face k)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (∃ a ∈ ({u,v} : Set (Vert M)), AffineMap.lineMap (L.mid u) (L.mid v) s = L.mid a) ∨
      AffineMap.lineMap (L.mid u) (L.mid v) s ∈ L.region k := by
  rcases hs.1.eq_or_lt with h | hs₀
  · subst s
    exact .inl ⟨u,mem_insert _ _,AffineMap.lineMap_apply_zero _ _⟩
  rcases hs.2.eq_or_lt with h | hs₁
  · subst s
    exact .inl ⟨v,by simp,AffineMap.lineMap_apply_one _ _⟩
  exact .inr (L.inside huv hu hv s ⟨hs₀,hs₁⟩)

/-- Coincident points on different unordered chords must be the same
crossing midpoint, even after passage through the chart. -/
theorem meet {u v w z : Vert M} (huv : R M u v) (hwz : R M w z)
    (hne : ({u,v} : Set (Vert M)) ≠ {w,z}) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (he : L.φ (AffineMap.lineMap (L.mid u) (L.mid v) s) =
      L.φ (AffineMap.lineMap (L.mid w) (L.mid z) t)) :
    ∃ a ∈ ({u,v} : Set (Vert M)) ∩ {w,z},
      L.φ (AffineMap.lineMap (L.mid u) (L.mid v) s) = L.φ (L.mid a) := by
  have h := L.inj (L.segment huv s hs) (L.segment hwz t ht) he
  obtain ⟨huv,i,hu,hv⟩ := huv
  obtain ⟨hwz,j,hw,hz⟩ := hwz
  have hij : i ≠ j := by
    rintro rfl
    exact hne (pair_unique huv hwz hu hv hw hz)
  rcases location L huv hu hv hs with ⟨a,ha,ea⟩ | hi <;>
    rcases location L hwz hw hz ht with ⟨b,hb,eb⟩ | hj
  · have hab := L.mid_inj (ea.symm.trans (h.trans eb))
    subst b
    exact ⟨a,⟨ha,hb⟩,congrArg L.φ ea⟩
  · rw [← h,ea] at hj
    exact (L.off_mid a j hj).elim
  · rw [h,eb] at hi
    exact (L.off_mid b i hi).elim
  · exact (disjoint_left.mp (L.disjoint hij) hi (h.symm ▸ hj)).elim

/-- The image of the straight chord drawing under the given chart. -/
def drawing : Route.Drawing (R M) p where
  vertex u := L.φ (L.mid u)
  edge u v := L.φ ∘ (AffineMap.lineMap (L.mid u) (L.mid v) : ℝ → ℝ × ℝ)
  cont h := L.cont.comp AffineMap.lineMap_continuous.continuousOn (fun _ ht => L.segment h _ ht)
  inj h := L.inj.comp (AffineMap.lineMap_injective ℝ (L.mid_inj.ne h.1)).injOn
    (fun _ ht => L.segment h _ ht)
  first _ := by simp
  last _ := by simp
  avoids h t ht := L.avoids _ (L.segment h t ht)
  far := L.far
  meet h k hn _ hs _ ht he := Chords.meet L h k hn hs ht he

/-- The distinguished crossing joins to the limiting point by a simple
arc. Every point before the end lies on the image of a closed chord. -/
theorem arc :
    ∃ g : ℝ → X, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
      g 0 = L.φ (L.mid (origin M)) ∧ g 1 = p ∧
      MapsTo g (Ico 0 1) (drawing L).trace :=
  Route.mesh_arc M (drawing L)

theorem trace_subset : (drawing L).trace ⊆ L.φ '' L.S := by
  rintro _ ⟨u,v,h,t,ht,rfl⟩
  exact ⟨_,L.segment h t ht,rfl⟩

end Quadrisecants.Chords
