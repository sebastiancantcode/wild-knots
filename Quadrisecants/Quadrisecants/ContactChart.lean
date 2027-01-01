import Quadrisecants.Windows

/-!
# A chart criterion for opening a family of contacts

The two compact parameter sets lie on opposite sides wherever their images
enter the chart. Every visit to the axis has a representative in each
interior. The two-visit bound then identifies the original pair with these
interior representatives.
-/

namespace Quadrisecants.ContactChart

open Set Realize Matching OpeningData

variable {E : Type*} [NormedAddCommGroup E]

structure Chart (h : ℝ → E) (T : Set ℝ) (C : Set (ℝ × ℝ)) where
  φ : Coord → Coord → E
  chart : Cone.Chart φ
  A : Set ℝ
  B : Set ℝ
  compactA : IsCompact A
  compactB : IsCompact B
  subA : A ⊆ T
  subB : B ⊆ T
  ordered : ∀ s ∈ A, ∀ t ∈ B, s < t
  up : ∀ s ∈ A, ∀ x y, h s = φ x y → 0 ≤ (y : ℝ)
  down : ∀ t ∈ B, ∀ x y, h t = φ x y → (y : ℝ) ≤ 0
  axis : ∀ s ∈ A ∪ B, ∀ x, h s = φ x Sided.zero →
    |(x : ℝ)| < 1 ∧ h s ∈ h '' interior A ∧ h s ∈ h '' interior B
  cover : ∀ q ∈ C, q.1 ∈ A ∧ q.2 ∈ B ∧ h q.1 ∈ range (Function.uncurry φ)

variable {h : ℝ → E} {T : Set ℝ} {C : Set (ℝ × ℝ)}

/-- The window opens all axis contacts between the interiors, including
every prescribed contact in the chart. -/
theorem Chart.window (D : Chart h T C) (hc : ContinuousOn h T) (hs : C ⊆ pairs h T)
    (htwo : ∀ v, {t ∈ T | h t = v}.encard ≤ 2) :
    ∃ V, C ⊆ V ∧ V ⊆ pairs h T ∧
      ∃ W : Windows.Window h V, W.K ⊆ T ∧ W.mask = Mask.full := by
  let V := {q ∈ pairs h T | q.1 ∈ interior D.A ∧ q.2 ∈ interior D.B ∧
    ∃ x, h q.1 = D.φ x Sided.zero}
  have axis (s) (hs' : s ∈ D.A ∪ D.B) (x) (he : h s = D.φ x Sided.zero) :
      |(x : ℝ)| < 1 ∧ ∃ q ∈ V, h q.1 = h s := by
    obtain ⟨hx, ⟨a, ha, ea⟩, ⟨b, hb, eb⟩⟩ := D.axis s hs' x he
    have ha' := interior_subset ha
    have hb' := interior_subset hb
    have hp : (a,b) ∈ pairs h T :=
      ⟨⟨D.subA ha', D.subB hb'⟩, D.ordered a ha' b hb', ea.trans eb.symm⟩
    exact ⟨hx, (a,b), ⟨hp, ha, hb, x, ea.trans he⟩, ea⟩
  have sub : C ⊆ V := by
    intro q hq
    obtain ⟨ha, hb, ⟨x,y⟩, he⟩ := D.cover q hq
    have eq : h q.1 = D.φ x y := he.symm
    have ez : y = Sided.zero := Subtype.ext (le_antisymm
      (D.down q.2 hb x y ((hs hq).2.2.symm.trans eq)) (D.up q.1 ha x y eq))
    obtain ⟨p, hp, ep⟩ := (axis q.1 (.inl ha) x (ez ▸ eq)).2
    exact unique_pair htwo hp.1 (hs hq) ep ▸ hp
  have hk := union_subset D.subA D.subB
  refine ⟨V, sub, fun _ hp ↦ hp.1, {
    φ := D.φ
    chart := D.chart
    K := D.A ∪ D.B
    compact := D.compactA.union D.compactB
    cont := hc.mono hk
    mask := Mask.full
    I := interior D.A
    J := interior D.B
    oi := isOpen_interior
    oj := isOpen_interior
    sep := disjoint_left.mpr fun t ha hb ↦
      lt_irrefl t (D.ordered t (interior_subset ha) t (interior_subset hb))
    left := interior_subset.trans subset_union_left
    right := interior_subset.trans subset_union_right
    up := fun t ht ↦ D.up t (interior_subset ht)
    down := fun t ht ↦ D.down t (interior_subset ht)
    axis := fun t ht x he ↦ (axis t ht x he).imp_right fun hv _ ↦ hv
    contacts := ?_ }, hk, rfl⟩
  rintro q ⟨_, ha, hb, x, he⟩
  exact ⟨ha, hb, x, zero_lt_one, he⟩

end Quadrisecants.ContactChart
