import Quadrisecants.GridSupportSubdivision

/-!
# Iterated refinement and splitting chains over two open sets

An eventually refining family has a fixed compact support from some
index onward. Every fine enough cell meeting this support belongs to
one member of the cover. Splitting its coefficients gives the two
chains at that grid level.
-/

namespace Quadrisecants.LiftedSplit.Grid
open Filter Set
noncomputable section

variable {A : Type*} {U V : Set Space}

theorem chainSupport_iterate (C : ℕ → A → Set Space) (r : (A →₀ ℤ) → A →₀ ℤ)
    (same : ∀ n w, chainSupport (C (n+1)) (r w) = chainSupport (C n) w)
    (n k : ℕ) (w : A →₀ ℤ) :
    chainSupport (C (n+k)) (r^[k] w) = chainSupport (C n) w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',show n + k.succ = n + k + 1 from rfl,same,ih]

theorem chainSupport_eventually (C : ℕ → A → Set Space) (r : (A →₀ ℤ) → A →₀ ℤ)
    (same : ∀ n w, chainSupport (C (n+1)) (r w) = chainSupport (C n) w)
    {f : ℕ → A →₀ ℤ} {m : ℕ} (step : ∀ n ≥ m, f (n+1) = r (f n)) :
    ∀ n ≥ m, chainSupport (C n) (f n) = chainSupport (C m) (f m) := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih => rw [step n hn,same,ih]

theorem split_on_cells (C : A → Set Space) (w : A →₀ ℤ)
    (sub : ∀ i, w i ≠ 0 → C i ⊆ U ∨ C i ⊆ V) :
    ∃ a b, SupportedIn C U a ∧ SupportedIn C V b ∧ a + b = w := by
  classical
  let a := w.filter (fun i => C i ⊆ U)
  refine ⟨a,w-a,?_,?_,by rw [add_comm,sub_add_cancel]⟩
  · intro i hi
    by_contra h
    exact hi (Finsupp.filter_apply_neg _ _ h)
  · intro i hi
    unfold a at hi
    by_cases h : C i ⊆ U
    · apply (hi _).elim
      rw [Finsupp.sub_apply,Finsupp.filter_apply_pos (fun j => C j ⊆ U) w h,sub_self]
    exact (sub i (by
      rw [Finsupp.sub_apply,Finsupp.filter_apply_neg (fun j => C j ⊆ U) w h,sub_zero] at hi
      exact hi)).resolve_left h

theorem eventually_split_support (C : ℕ → A → Set Space) (r : (A →₀ ℤ) → A →₀ ℤ)
    (same : ∀ n w, chainSupport (C (n+1)) (r w) = chainSupport (C n) w)
    (comp : ∀ n i, IsCompact (C n i)) (inside : ∀ n i, ∃ p, C n i ⊆ cell n p)
    (ou : IsOpen U) (ov : IsOpen V) (f : ℕ → A →₀ ℤ)
    (hf : ∀ᶠ n in atTop, f (n+1) = r (f n) ∧ SupportedIn (C n) (U ∪ V) (f n)) :
    ∀ᶠ n in atTop, ∃ a b, SupportedIn (C n) U a ∧ SupportedIn (C n) V b ∧ a+b = f n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hf
  have stable := chainSupport_eventually C r same (f := f) (m := m)
    fun n hn => (hm n hn).1
  have sub := (supportedIn_iff _).mp (hm m le_rfl).2
  obtain ⟨N,hN⟩ := cell_fine (compact_chainSupport (comp m) (f m)) ou ov sub
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop N] with n hn hNn
  apply split_on_cells
  intro i hi
  obtain ⟨p,hp⟩ := inside n i
  rcases (C n i).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · exact Or.inl (by rw [empty]; exact empty_subset _)
  have h : x ∈ chainSupport (C m) (f m) := by
    rw [← stable n hn]
    exact mem_chainSupport.mpr ⟨i,hi,hx⟩
  exact (hN n hNn p ⟨x,hp hx,h⟩).imp (hp.trans ·) (hp.trans ·)

theorem vertexCell_compact (n : ℕ) (p : Cube) : IsCompact (vertexCell n p) := isCompact_singleton

theorem split_cube (ou : IsOpen U) (ov : IsOpen V) (f : ℕ → Cube →₀ ℤ)
    (hf : ∀ᶠ n in atTop, f (n+1) = refineCube (f n) ∧
      SupportedIn (cell n) (U ∪ V) (f n)) :
    ∀ᶠ n in atTop, ∃ a b, SupportedIn (cell n) U a ∧
      SupportedIn (cell n) V b ∧ a+b = f n :=
  eventually_split_support cell refineCube chainSupport_refineCube cell_compact
    (fun _ p => ⟨p,Subset.rfl⟩) ou ov f hf

theorem split_face (ou : IsOpen U) (ov : IsOpen V) (f : ℕ → Face →₀ ℤ)
    (hf : ∀ᶠ n in atTop, f (n+1) = refineFace (f n) ∧
      SupportedIn (faceCell n) (U ∪ V) (f n)) :
    ∀ᶠ n in atTop, ∃ a b, SupportedIn (faceCell n) U a ∧
      SupportedIn (faceCell n) V b ∧ a+b = f n :=
  eventually_split_support faceCell refineFace chainSupport_refineFace faceCell_compact
    (fun n f => ⟨f.2,faceCell_cell n f⟩) ou ov f hf

theorem split_edge (ou : IsOpen U) (ov : IsOpen V) (f : ℕ → Edge →₀ ℤ)
    (hf : ∀ᶠ n in atTop, f (n+1) = refineEdge (f n) ∧
      SupportedIn (edgeCell n) (U ∪ V) (f n)) :
    ∀ᶠ n in atTop, ∃ a b, SupportedIn (edgeCell n) U a ∧
      SupportedIn (edgeCell n) V b ∧ a+b = f n :=
  eventually_split_support edgeCell refineEdge chainSupport_refineEdge edgeCell_compact
    (fun n e => ⟨e.2,edgeCell_cell n e⟩) ou ov f hf

theorem split_vertex (ou : IsOpen U) (ov : IsOpen V) (f : ℕ → Cube →₀ ℤ)
    (hf : ∀ᶠ n in atTop, f (n+1) = refineVertex (f n) ∧
      SupportedIn (vertexCell n) (U ∪ V) (f n)) :
    ∀ᶠ n in atTop, ∃ a b, SupportedIn (vertexCell n) U a ∧
      SupportedIn (vertexCell n) V b ∧ a+b = f n :=
  eventually_split_support vertexCell refineVertex chainSupport_refineVertex vertexCell_compact
    (fun n p => ⟨p,(vertexCell_edge n (.x,p)).trans (edgeCell_cell n (.x,p))⟩) ou ov f hf

end
end Quadrisecants.LiftedSplit.Grid
