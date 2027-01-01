import Quadrisecants.Route
import Quadrisecants.StripSigns

/-!
# A separating arc from a sufficiently fine triangulation

The sign function and all band tolerances are chosen before the
triangulation. A geometric realization of a mesh is still required.
-/
namespace Quadrisecants.StripArc

open Set Crossings Route Metric

variable {S X P F : Type*} [MetricSpace S] [MetricSpace X] {p : X}
variable {A B E : Set S} {t f : S → ℝ} {d : ℝ} {K : ℕ → Set S} {δ : ℕ → ℝ}

def Clear (A B : Set S) (K : ℕ → Set S) (f : S → ℝ) (δ : ℕ → ℝ) : Prop :=
  ∀ n, ∀ C ⊆ K n, diam C ≤ δ n → (∃ x ∈ C, f x < 0) → (∃ y ∈ C, 0 ≤ f y) →
    Disjoint C A ∧ Disjoint C B

theorem choose_sizes (ha : IsClosed A) (hb : IsClosed B) (hd : Disjoint A B)
    (he : IsCompact E) (ht : ContinuousOn t E)
    (hl : ∀ x ∈ A ∩ E, t x < d) (hr : ∀ x ∈ B ∩ E, d < t x)
    (hk : ∀ n, IsCompact (K n)) :
    ∃ (f : S → ℝ) (δ : ℕ → ℝ), Continuous f ∧ (∀ x ∈ A, f x < 0) ∧
      (∀ x ∈ B, 0 < f x) ∧ (∀ x ∈ E, f x = t x - d) ∧
      (∀ n, 0 < δ n) ∧ Clear A B K f δ := by
  obtain ⟨f,hf,hn,hp,ht⟩ := StripSigns.extend ha hb hd he ht hl hr
  choose δ hδ hc using fun n => StripSigns.clearance ha hb hf hn hp (hk n)
  exact ⟨f,δ,hf,hn,hp,ht,hδ,hc⟩

variable {M : Mesh P F} {D : Drawing (Crossings.R M) p} {φ : S → X}

/-- A triangle contains its vertices and the drawing of the segment
joining any two mixed edges of the triangle. The function φ maps the
strip to the slit disk. -/
structure Fine (M : Mesh P F) (D : Drawing (Crossings.R M) p)
    (φ : S → X) (K : ℕ → Set S) (f : S → ℝ) (δ : ℕ → ℝ) where
  pos : P → S
  color : ∀ i, M.col i = true ↔ f (pos i) < 0
  cell : F → Set S
  vertex : ∀ k i, i ∈ M.face k → pos i ∈ cell k
  size : ∀ k, ∃ n, cell k ⊆ K n ∧ diam (cell k) ≤ δ n
  inside : ∀ {u v}, Crossings.R M u v → ∀ k, u.val ⊆ M.face k → v.val ⊆ M.face k →
    D.edge u v '' Icc 0 1 ⊆ φ '' cell k

variable (G : Fine M D φ K f δ)

theorem Fine.mixed_clear (hc : Clear A B K f δ)
    {u : Vert M} {k : F} (hu : u.val ⊆ M.face k) :
    Disjoint (G.cell k) A ∧ Disjoint (G.cell k) B := by
  obtain ⟨i,j,hne,he⟩ := u.property.1
  rw [he] at hu
  have hi := G.vertex k i (hu (mem_insert _ _))
  have hj := G.vertex k j (hu (mem_insert_of_mem _ (mem_singleton _)))
  obtain ⟨n,hk,hδ⟩ := G.size k
  apply hc n _ hk hδ
  · by_cases h : M.col i = true
    · exact ⟨_,hi,(G.color i).mp h⟩
    · have hj' : M.col j = true := by
        revert hne h
        cases M.col i <;> cases M.col j <;> simp
      exact ⟨_,hj,(G.color j).mp hj'⟩
  · by_cases h : M.col i = true
    · exact ⟨_,hj,le_of_not_gt fun hh => hne (h.trans ((G.color j).mpr hh).symm)⟩
    · exact ⟨_,hi,le_of_not_gt fun hh => h ((G.color i).mpr hh)⟩

include G in
theorem Fine.trace (hc : Clear A B K f δ) :
    D.trace ⊆ φ '' (A ∪ B)ᶜ := by
  rintro x ⟨u,v,h,hx⟩
  obtain ⟨k,h₁,h₂⟩ := h.2
  obtain ⟨da,db⟩ := G.mixed_clear hc (u := u) h₁
  obtain ⟨s,hs,eq⟩ := G.inside h k h₁ h₂ hx
  exact ⟨s,fun hh => hh.elim (disjoint_left.mp da hs) (disjoint_left.mp db hs),eq⟩

include G in
theorem Fine.arc (hc : Clear A B K f δ) :
    ∃ g : ℝ → X, ContinuousOn g (Icc 0 1) ∧ InjOn g (Icc 0 1) ∧
      g 0 = D.vertex (origin M) ∧ g 1 = p ∧ MapsTo g (Ico 0 1) (φ '' (A ∪ B)ᶜ) := by
  obtain ⟨g,hg,hi,hs,ht,him⟩ := mesh_arc M D
  exact ⟨g,hg,hi,hs,ht,fun _ hx => G.trace hc (him hx)⟩

end Quadrisecants.StripArc
