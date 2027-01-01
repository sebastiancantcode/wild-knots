import Quadrisecants.TraceLocal

/-!
# From integer local indices to conserved weights

Clopens of a compact fiber have open representatives whose frontiers miss
the fiber. Dividing the index of such a representative by the total index
gives a signed weight. Over an open set of the base a relatively clopen
piece has a single representative valid throughout the open set.
-/

namespace Quadrisecants.Trace

noncomputable section
open Set Filter
open scoped Topology

variable {X Y : Type*} [TopologicalSpace X] {f : X → Y}

/-- The part of the fiber over `y` lying in `V`. -/
abbrev piece (f : X → Y) (y : Y) (V : Set X) : Set (FiberAt f y) :=
  (Subtype.val : FiberAt f y → X) ⁻¹' V

/-- Open sets on which the local index over `y` can be evaluated. -/
def IndexValid (f : X → Y) (y : Y) (V : Set X) : Prop :=
  IsOpen V ∧ Disjoint (f ⁻¹' {y}) (frontier V)

/-- An integer index with fixed nonzero total. The value of `count` outside
the valid pairs plays no role in the construction. -/
structure LocalIndex [TopologicalSpace Y] (f : X → Y) where
  count : Y → Set X → ℤ
  m : ℤ
  nonzero : m ≠ 0
  empty : ∀ y, count y ∅ = 0
  total : ∀ y, count y univ = m
  congr : ∀ y V W, IndexValid f y V → IndexValid f y W →
    piece f y V = piece f y W → count y V = count y W
  add : ∀ y V W, IndexValid f y V → IndexValid f y W →
    Disjoint V W → count y (V ∪ W) = count y V + count y W
  stable : ∀ y V, IndexValid f y V → ∀ᶠ z in 𝓝 y, count z V = count y V

namespace IndexValid

variable {y : Y} {V W : Set X}

theorem empty : IndexValid f y ∅ := ⟨isOpen_empty, by simp⟩

theorem univ : IndexValid f y Set.univ := ⟨isOpen_univ, by simp⟩

theorem union (hv : IndexValid f y V) (hw : IndexValid f y W) :
    IndexValid f y (V ∪ W) := by
  refine ⟨hv.1.union hw.1, disjoint_left.mpr fun x hx h => ?_⟩
  rcases frontier_union_subset V W h with h | h
  · exact disjoint_left.mp hv.2 hx h.1
  · exact disjoint_left.mp hw.2 hx h.2

theorem of_split (hv : IsOpen V) (hw : IsOpen W) (hd : Disjoint V W)
    (hc : f ⁻¹' {y} ⊆ V ∪ W) : IndexValid f y V := by
  refine ⟨hv, disjoint_left.mpr fun x hx h => ?_⟩
  rcases hc hx with hV | hW
  · apply h.2
    rwa [hv.interior_eq]
  · have sub : V ⊆ Wᶜ := fun _ h₁ h₂ => disjoint_left.mp hd h₁ h₂
    exact (closure_minimal sub hw.isClosed_compl h.1) hW

variable [TopologicalSpace Y]

/-- A fiber clopen is represented by separating its two compact sides. -/
theorem represent [T2Space X] (hf : IsProperMap f) {A : Set (FiberAt f y)}
    (ha : IsClopen A) : ∃ U, IndexValid f y U ∧ piece f y U = A := by
  let _ := compact_fiber hf y
  have ka : IsCompact ((Subtype.val : FiberAt f y → X) '' A) :=
    ha.isClosed.isCompact.image continuous_subtype_val
  have kb : IsCompact ((Subtype.val : FiberAt f y → X) '' Aᶜ) :=
    ha.compl.isClosed.isCompact.image continuous_subtype_val
  obtain ⟨U, W, hu, hw, hau, hbw, hd⟩ := SeparatedNhds.of_isCompact_isCompact ka kb
    (disjoint_image_of_injective Subtype.val_injective disjoint_compl_right)
  refine ⟨U, of_split hu hw hd ?_, ?_⟩
  · intro x hx
    by_cases h : (⟨x, hx⟩ : FiberAt f y) ∈ A
    · exact .inl (hau ⟨⟨x, hx⟩, h, rfl⟩)
    · exact .inr (hbw ⟨⟨x, hx⟩, h, rfl⟩)
  · ext x
    refine ⟨fun h => ?_, fun h => hau ⟨x, h, rfl⟩⟩
    by_contra hn
    exact disjoint_left.mp hd h (hbw ⟨x, hn, rfl⟩)

/-- Disjoint clopens have disjoint representatives. Removing the closure
of the first representative from the second preserves its fiber piece. -/
theorem represent_disjoint [T2Space X] (hf : IsProperMap f) {A B : Set (FiberAt f y)}
    (ha : IsClopen A) (hb : IsClopen B) (hd : Disjoint A B) :
    ∃ U V, IndexValid f y U ∧ IndexValid f y V ∧ Disjoint U V ∧
      piece f y U = A ∧ piece f y V = B := by
  obtain ⟨U, hu, ea⟩ := represent hf ha
  obtain ⟨V, hv, eb⟩ := represent hf hb
  have d : Disjoint (piece f y U) (piece f y V) := by rwa [ea, eb]
  refine ⟨U, V ∩ (closure U)ᶜ, hu, ?_, ?_, ea, ?_⟩
  · refine ⟨hv.1.inter isClosed_closure.isOpen_compl, disjoint_left.mpr fun x hx h => ?_⟩
    rcases frontier_inter_subset _ _ h with h | h
    · exact disjoint_left.mp hv.2 hx h.1
    · have h' := h.2
      rw [frontier_compl] at h'
      exact disjoint_left.mp hu.2 hx (frontier_closure_subset h')
  · exact disjoint_left.mpr fun _ h h' => h'.2 (subset_closure h)
  · rw [← eb]
    ext x
    refine ⟨fun h => h.1, fun h => ⟨h, fun hc => ?_⟩⟩
    refine disjoint_left.mp hu.2 x.property ⟨hc, fun hi => ?_⟩
    have hx : x.val ∈ U := interior_subset hi
    exact disjoint_left.mp d (show x ∈ piece f y U from hx) h

end IndexValid

namespace LocalIndex

variable [TopologicalSpace Y] (D : LocalIndex f)

/-- The normalized index on representable pieces, extended by zero. -/
def mass (y : Y) (A : Set (FiberAt f y)) : ℚ := by
  classical
  exact if h : ∃ V, IndexValid f y V ∧ piece f y V = A then
    (D.count y h.choose : ℚ) / D.m else 0

theorem mass_eq {y : Y} {V : Set X} (hv : IndexValid f y V) :
    D.mass y (piece f y V) = (D.count y V : ℚ) / D.m := by
  classical
  have h : ∃ W, IndexValid f y W ∧ piece f y W = piece f y V := ⟨V, hv, rfl⟩
  rw [mass, dite_eq_left h, D.congr y _ V h.choose_spec.1 hv h.choose_spec.2]

variable [T2Space X]

def weights (hf : IsProperMap f) (y : Y) : Weights (FiberAt f y) where
  mass := D.mass y
  empty := by
    change D.mass y (piece f y ∅) = 0
    rw [D.mass_eq IndexValid.empty, D.empty, Int.cast_zero, zero_div]
  add := by
    intro A B ha hb hd
    obtain ⟨V, W, hv, hw, d, ea, eb⟩ := IndexValid.represent_disjoint hf ha hb hd
    rw [← ea, ← eb, show piece f y V ∪ piece f y W = piece f y (V ∪ W) from rfl,
      D.mass_eq (hv.union hw), D.mass_eq hv, D.mass_eq hw, D.add y V W hv hw d,
      Int.cast_add, add_div]
  total := by
    change D.mass y (piece f y univ) = 1
    rw [D.mass_eq IndexValid.univ, D.total, div_self (Int.cast_ne_zero.mpr D.nonzero)]

theorem conservedOn (hf : IsProperMap f) (O : Set Y) (ho : IsOpen O) :
    ConservedOn O (D.weights hf) := by
  intro C hc
  have so : IsOpen (f ⁻¹' O) := ho.preimage hf.continuous
  have open_part (A : Set X) (ha : IsOpen ((Subtype.val : ↥(f ⁻¹' O) → X) ⁻¹' A)) :
      IsOpen (A ∩ f ⁻¹' O) := by
    simpa only [image_preimage_eq_inter_range, Subtype.range_coe] using
      so.isOpenMap_subtype_val _ ha
  let V := C ∩ f ⁻¹' O
  have valid (y : O) : IndexValid f y.val V := by
    refine IndexValid.of_split (open_part C hc.isOpen) (open_part Cᶜ hc.compl.isOpen)
      (disjoint_left.mpr fun _ h h' => h'.1 h.1) ?_
    intro x hx
    have hx' : f x ∈ O := (show f x = y.val from hx).symm ▸ y.property
    by_cases h : x ∈ C
    · exact .inl ⟨h, hx'⟩
    · exact .inr ⟨h, hx'⟩
  have formula (y : O) :
      (D.weights hf y.val).mass (piece f y.val C) = (D.count y.val V : ℚ) / D.m := by
    have e : piece f y.val C = piece f y.val V := by
      ext x
      exact ⟨fun h => ⟨h, show f x.val ∈ O from
        (show f x.val = y.val from x.property).symm ▸ y.property⟩, fun h => h.1⟩
    rw [e]
    exact D.mass_eq (valid y)
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
  filter_upwards [(continuous_subtype_val.tendsto y).eventually (D.stable y.val V (valid y))]
    with z hz
  rw [formula z, formula y, hz]

theorem exists_weights (D : LocalIndex f) (hf : IsProperMap f) :
    ∃ μ : ∀ y, Weights (FiberAt f y), ∀ O, IsOpen O → ConservedOn O μ :=
  ⟨D.weights hf, D.conservedOn hf⟩

end LocalIndex
end
end Quadrisecants.Trace
