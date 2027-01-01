import Quadrisecants.Columns
import Mathlib.Topology.Maps.Proper.Basic

/-! The two open parts of a graph complement defined by unobstructed
vertical rays. No extension of the graph height is needed. -/

namespace Quadrisecants.Columns

open Set

variable {T : Type*} {Z : Set (T × ℝ)}

def upward (Z : Set (T × ℝ)) : Set (T × ℝ) :=
  {a | ∀ z : ℝ, a.2 ≤ z → (a.1, z) ∉ Z}

def downward (Z : Set (T × ℝ)) : Set (T × ℝ) :=
  {a | ∀ z : ℝ, z ≤ a.2 → (a.1, z) ∉ Z}

/-- The overlap consists of all the completely unobstructed columns. -/
theorem upward_inter_downward (Z : Set (T × ℝ)) :
    upward Z ∩ downward Z = Prod.fst ⁻¹' (Prod.fst '' Z)ᶜ := by
  ext ⟨i, t⟩
  constructor
  · rintro ⟨hu, hd⟩ ⟨⟨j, z⟩, hz, (e : j = i)⟩
    subst j
    exact (le_total t z).elim (fun h => hu z h hz) (fun h => hd z h hz)
  · intro h
    have miss (z : ℝ) : (i, z) ∉ Z := fun hz => h ⟨(i, z), hz, rfl⟩
    exact ⟨fun z _ => miss z, fun z _ => miss z⟩

theorem upward_union_downward_of_unique
    (hu : ∀ i z w, (i, z) ∈ Z → (i, w) ∈ Z → z = w) :
    upward Z ∪ downward Z = Zᶜ := by
  ext ⟨i, t⟩
  constructor
  · exact fun h => h.elim (fun h => h t le_rfl) (fun h => h t le_rfl)
  · intro ht
    by_cases h : (i, t) ∈ upward Z
    · exact .inl h
    · change ¬ ∀ z : ℝ, t ≤ z → (i, z) ∉ Z at h
      push Not at h
      obtain ⟨z, htz, hz⟩ := h
      refine .inr fun w hwt hw => ?_
      have e : t = z := le_antisymm htz ((hu i z w hz hw).trans_le hwt)
      exact ht (e.symm ▸ hz)

section Topology

variable [TopologicalSpace T]

theorem HeightGraph.unique (hZ : HeightGraph Z) :
    ∀ i z w, (i, z) ∈ Z → (i, w) ∈ Z → z = w := by
  obtain ⟨C, _, g, _, rfl⟩ := hZ
  rintro i z w ⟨x, hx⟩ ⟨y, hy⟩
  have hxy : x = y := Subtype.ext ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)
  subst y
  exact congrArg Prod.snd (hx.symm.trans hy)

theorem HeightGraph.compact [CompactSpace T] (hZ : HeightGraph Z) : IsCompact Z := by
  obtain ⟨C, hC, g, hg, rfl⟩ := hZ
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hC.isCompact
  exact isCompact_range (continuous_subtype_val.prodMk hg)

theorem upward_union_downward (hZ : HeightGraph Z) : upward Z ∪ downward Z = Zᶜ :=
  upward_union_downward_of_unique hZ.unique

variable [T2Space T]

/-- Project the closed set of pairs consisting of an observer and a
blocking point, with the latter in the compact space Z. -/
private theorem isOpen_visible (hZ : IsCompact Z) {R : ℝ → ℝ → Prop}
    (hR : IsClosed {p : ℝ × ℝ | R p.1 p.2}) :
    IsOpen {a : T × ℝ | ∀ z : ℝ, R a.2 z → (a.1, z) ∉ Z} := by
  let _ : CompactSpace Z := isCompact_iff_compactSpace.mp hZ
  let B := {p : (T × ℝ) × Z | p.1.1 = p.2.val.1 ∧ R p.1.2 p.2.val.2}
  have c : Continuous (fun p : (T × ℝ) × Z => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hb : IsClosed B :=
    (isClosed_eq (continuous_fst.comp continuous_fst) c.fst).inter
      (hR.preimage ((continuous_snd.comp continuous_fst).prodMk c.snd))
  have eq : {a : T × ℝ | ∀ z : ℝ, R a.2 z → (a.1, z) ∉ Z} = (Prod.fst '' B)ᶜ := by
    ext ⟨i, t⟩
    constructor
    · rintro h ⟨⟨a, ⟨⟨j, z⟩, hz⟩⟩, ⟨he, hr⟩, (rfl : a = (i, t))⟩
      change i = j at he
      subst j
      exact h z hr hz
    · exact fun h z hr hz => h ⟨((i, t), ⟨(i, z), hz⟩), ⟨rfl, hr⟩, rfl⟩
  rw [eq]
  exact (isClosedMap_fst_of_compactSpace _ hb).isOpen_compl

theorem isOpen_upward (hZ : IsCompact Z) : IsOpen (upward Z) :=
  isOpen_visible hZ (R := (· ≤ ·)) (isClosed_le continuous_fst continuous_snd)

theorem isOpen_downward (hZ : IsCompact Z) : IsOpen (downward Z) :=
  isOpen_visible hZ (R := fun x y => y ≤ x) (isClosed_le continuous_snd continuous_fst)

end Topology

end Quadrisecants.Columns
