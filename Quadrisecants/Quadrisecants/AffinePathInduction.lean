import Mathlib.Topology.Subpath

/-! Checking a property of paths in local coordinates. Chart changes
are constant paths with two different endpoint charts. The representative
of the path may be required to lie in an arbitrary subset. -/

namespace Quadrisecants.Trace

open Set unitInterval

variable {Y ι : Type*} [TopologicalSpace Y] {U : ι → Set Y}

theorem chart_induction_on (opens : ∀ i, IsOpen (U i)) (W : Set Y)
    (P : ∀ {x y : Y}, Path.Homotopic.Quotient x y → ∀ {i j : ι}, x ∈ U i → y ∈ U j → Prop)
    (refl : ∀ {x i j} (hi : x ∈ U i) (hj : x ∈ U j), x ∈ W → P (.refl x) hi hj)
    (chart : ∀ {x y} (p : Path x y) {i} (hi : x ∈ U i) (hj : y ∈ U i),
      (∀ t, p t ∈ U i ∩ W) → P (.mk p) hi hj)
    (trans : ∀ {x y z} (p : Path.Homotopic.Quotient x y) (r : Path.Homotopic.Quotient y z)
      {i j k} (hi : x ∈ U i) (hj : y ∈ U j) (hk : z ∈ U k),
      P p hi hj → P r hj hk → P (p.trans r) hi hk)
    {x y} (p : Path x y) (hp : ∀ t, p t ∈ W) (cover : ∀ t, ∃ i, p t ∈ U i)
    {i j} (hi : x ∈ U i) (hj : y ∈ U j) : P (.mk p) hi hj := by
  obtain ⟨t, ht, mono, ⟨N, hN⟩, sub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun k => (opens k).preimage p.continuous)
      (fun s _ => mem_iUnion.mpr (cover s))
  have initial (n : ℕ) : ∀ {a b} (ha : p (t 0) ∈ U a) (hb : p (t n) ∈ U b),
      P (.mk (p.subpath (t 0) (t n))) ha hb := by
    induction n with
    | zero =>
      intro a b ha hb
      rw [Path.subpath_self]
      exact refl ha hb (hp _)
    | succ n ih =>
      intro a b ha hb
      obtain ⟨k, hk⟩ := sub n
      have le := mono (Nat.le_succ n)
      have left : p (t n) ∈ U k := hk (left_mem_Icc.mpr le)
      have right : p (t (n + 1)) ∈ U k := hk (right_mem_Icc.mpr le)
      have step := chart (p.subpath (t n) (t (n + 1))) left right (by
        intro s
        have h := show p.subpath (t n) (t (n + 1)) s ∈ range (p.subpath (t n) (t (n + 1))) from ⟨s, rfl⟩
        rw [p.range_subpath_of_le _ _ le] at h
        obtain ⟨u, hu, e⟩ := h
        rw [← e]
        exact ⟨hk hu, hp u⟩)
      have h := trans _ _ ha left right (ih ha left) step
      rw [Path.Homotopic.mk_subpath_trans_mk_subpath] at h
      have h' := trans _ _ ha right hb h (refl right hb (hp _))
      rwa [Path.Homotopic.Quotient.trans_refl] at h'
  have full := @initial N
  rw [ht, hN N le_rfl, Path.subpath_zero_one] at full
  have uncast {a b} (ea : a = x) (eb : b = y)
      (h : ∀ {l r} (hl : a ∈ U l) (hr : b ∈ U r), P (.mk (p.cast ea eb)) hl hr) :
      P (.mk p) hi hj := by
    subst a b
    exact h hi hj
  exact uncast p.source p.target full

/-- It suffices to check a composition-stable property of path classes
on the chart changes and on paths contained in a single chart. -/
theorem chart_induction (opens : ∀ i, IsOpen (U i)) (cover : ∀ y, ∃ i, y ∈ U i)
    (P : ∀ {x y : Y}, Path.Homotopic.Quotient x y → ∀ {i j : ι}, x ∈ U i → y ∈ U j → Prop)
    (refl : ∀ {x i j} (hi : x ∈ U i) (hj : x ∈ U j), P (.refl x) hi hj)
    (chart : ∀ {x y} (p : Path x y) {i} (hi : x ∈ U i) (hj : y ∈ U i),
      (∀ t, p t ∈ U i) → P (.mk p) hi hj)
    (trans : ∀ {x y z} (p : Path.Homotopic.Quotient x y) (r : Path.Homotopic.Quotient y z)
      {i j k} (hi : x ∈ U i) (hj : y ∈ U j) (hk : z ∈ U k),
      P p hi hj → P r hj hk → P (p.trans r) hi hk)
    {x y} (p : Path.Homotopic.Quotient x y) {i j} (hi : x ∈ U i) (hj : y ∈ U j) :
    P p hi hj := by
  obtain ⟨p⟩ := p
  exact chart_induction_on opens univ P (fun h k _ => refl h k)
    (fun {_ _} q {_} h k l => chart q h k (fun t => (l t).1)) trans p
    (fun t => mem_univ _) (fun t => cover _) hi hj

end Quadrisecants.Trace
