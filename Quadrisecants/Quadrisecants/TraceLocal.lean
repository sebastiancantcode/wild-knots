import Quadrisecants.FiberSum
import Quadrisecants.PatchOrigins

/-!
# Locally constant traces for a proper map

The finite set of values on one fiber suffices for a common partition of
all nearby fibers. A value may disappear, contributing an empty piece.
-/

namespace Quadrisecants.Trace

noncomputable section
open Set Filter
open scoped Topology

abbrev FiberAt {X Y : Type*} (f : X → Y) (y : Y) := ↥(f ⁻¹' {y})

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
  {M N : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]

/-- Conservation asks for local constancy of the weight of each fixed
clopen set, measured on the moving fibers. -/
def Conserved (μ : ∀ y, Weights (FiberAt f y)) : Prop :=
  ∀ C : Set X, IsClopen C →
    IsLocallyConstant (fun y => (μ y).mass ((Subtype.val : FiberAt f y → X) ⁻¹' C))

/-- On a chart, the testing sets only need to be clopen relative to
the part of the source lying over the chart. -/
def ConservedOn (O : Set Y) (μ : ∀ y, Weights (FiberAt f y)) : Prop :=
  ∀ C : Set X, IsClopen ((Subtype.val : ↥(f ⁻¹' O) → X) ⁻¹' C) →
    IsLocallyConstant (fun y : O =>
      (μ y.val).mass ((Subtype.val : FiberAt f y.val → X) ⁻¹' C))

theorem compact_fiber (hf : IsProperMap f) (y : Y) : CompactSpace (FiberAt f y) :=
  isCompact_iff_compactSpace.mp (hf.isCompact_preimage isCompact_singleton)

/-- Compute a prescribed fiber trace by a fixed finite set of possible
values. Empty parts in the partition have weight zero. -/
private theorem sum_formula (hf : IsProperMap f) (μ : ∀ y, Weights (FiberAt f y))
    (p : X → M) (y : Y) (s : Set M) [Fintype s] (hs : ∀ x : FiberAt f y, p x.val ∈ s)
    (b : LocallyConstant (FiberAt f y) M) (hb : ∀ x, b x = p x.val) :
    let _ := compact_fiber hf y
    (μ y).integrate b =
      ∑ m : s, (μ y).mass ((Subtype.val : FiberAt f y → X) ⁻¹' {x | p x = m.val}) • m.val := by
  let _ := compact_fiber hf y
  have hp : IsLocallyConstant (fun x : FiberAt f y => p x.val) := by
    rw [← show (b : FiberAt f y → M) = (fun x => p x.val) from funext hb]
    exact b.isLocallyConstant
  refine (μ y).integrate_eq_sum b
    (fun m : s => (Subtype.val : FiberAt f y → X) ⁻¹' {x | p x = m.val})
    Subtype.val (fun m => hp.isClopen_fiber m.val) ?_ ?_
    (fun _ x h => (hb x).trans h)
  · intro m n h
    exact disjoint_left.mpr fun x hm hn =>
      h (Subtype.ext ((show p x.val = m.val from hm).symm.trans hn))
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨p x.val, hs x⟩, rfl⟩

theorem isLocallyConstantOn (hf : IsProperMap f) (μ : ∀ y, Weights (FiberAt f y))
    (O : Set Y) (ho : IsOpen O) (h : ConservedOn O μ) (p : X → M)
    (hp : IsLocallyConstant (fun x : ↥(f ⁻¹' O) => p x.val)) (g : Y → M)
    (hg : ∀ y ∈ O, let _ := compact_fiber hf y
      ∃ b : LocallyConstant (FiberAt f y) M, (∀ x, b x = p x.val) ∧ (μ y).integrate b = g y) :
    IsLocallyConstant (fun y : O => g y.val) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
  let _ := compact_fiber hf a.val
  obtain ⟨b, hb, _⟩ := hg a.val a.property
  let s := range b
  let _ : Fintype s := b.range_finite.fintype
  let U := (Subtype.val : ↥(f ⁻¹' O) → X) '' ((fun x : ↥(f ⁻¹' O) => p x.val) ⁻¹' s)
  have hu : IsOpen U := (ho.preimage hf.continuous).isOpenMap_subtype_val _ (hp s)
  have sub : f ⁻¹' {a.val} ⊆ U := by
    intro x hx
    exact ⟨⟨x, show f x ∈ O from (show f x = a.val from hx).symm ▸ a.property⟩,
      ⟨⟨x, hx⟩, hb _⟩, rfl⟩
  obtain ⟨V, hv, ha, hV⟩ := Fiber.full_neighborhood hf.isClosedMap hu sub
  have formula (y : O) (hy : y.val ∈ V) :
      g y.val = ∑ m : s, (μ y.val).mass
        ((Subtype.val : FiberAt f y.val → X) ⁻¹' {x | p x = m.val}) • m.val := by
    obtain ⟨c, hc, he⟩ := hg y.val y.property
    refine he.symm.trans (sum_formula hf μ p y.val s ?_ c hc)
    intro x
    have hx : f x.val ∈ V := (show f x.val = y.val from x.property).symm ▸ hy
    obtain ⟨w, hw, ew⟩ := hV hx
    exact (show w.val = x.val from ew) ▸ (show p w.val ∈ s from hw)
  have same : ∀ᶠ y in 𝓝 a, ∀ m : s,
      (μ y.val).mass ((Subtype.val : FiberAt f y.val → X) ⁻¹' {x | p x = m.val}) =
      (μ a.val).mass ((Subtype.val : FiberAt f a.val → X) ⁻¹' {x | p x = m.val}) := by
    refine eventually_all.mpr fun m => ?_
    exact (IsLocallyConstant.iff_eventually_eq _).mp
      (h {x | p x = m.val} (hp.isClopen_fiber m.val)) a
  filter_upwards [(hv.preimage continuous_subtype_val).mem_nhds
    (show a ∈ (Subtype.val : O → Y) ⁻¹' V from ha), same] with y hy he
  rw [formula y hy, formula a ha]
  exact Finset.sum_congr rfl fun m _ => congrArg (fun q : ℚ => q • m.val) (he m)

def restrictFiber (f : X → Y) (p : LocallyConstant X M) (y : Y) :
    LocallyConstant (FiberAt f y) M :=
  p.comap ⟨Subtype.val, continuous_subtype_val⟩

def fiberTrace (hf : IsProperMap f) (μ : ∀ y, Weights (FiberAt f y))
    (p : LocallyConstant X M) (y : Y) : M :=
  let _ := compact_fiber hf y
  (μ y).integrate (restrictFiber f p y)

variable {μ : ∀ y, Weights (FiberAt f y)}

theorem Conserved.isLocallyConstant (hμ : Conserved μ) (hf : IsProperMap f)
    (p : LocallyConstant X M) : IsLocallyConstant (fiberTrace hf μ p) := by
  have h : ConservedOn univ μ := by
    intro C hc
    let i : X → ↥(f ⁻¹' (univ : Set Y)) := fun x => ⟨x, mem_univ _⟩
    have ci : Continuous i := continuous_id.subtype_mk _
    have hC : IsClopen C := hc.preimage ci
    exact fun s => (hμ C hC s).preimage continuous_subtype_val
  have lc := isLocallyConstantOn hf μ univ isOpen_univ h p
    (fun s => (p.isLocallyConstant s).preimage continuous_subtype_val) (fiberTrace hf μ p)
    (fun y _ => ⟨restrictFiber f p y, fun _ => rfl, rfl⟩)
  let j : Y → ↥(univ : Set Y) := fun y => ⟨y, mem_univ _⟩
  have cj : Continuous j := continuous_id.subtype_mk _
  exact fun s => (lc s).preimage cj

def Conserved.sectionTrace (hμ : Conserved μ) (hf : IsProperMap f)
    (p : LocallyConstant X M) : LocallyConstant Y M :=
  ⟨fiberTrace hf μ p, hμ.isLocallyConstant hf p⟩

@[simp] theorem Conserved.sectionTrace_apply (hμ : Conserved μ) (hf : IsProperMap f)
    (p : LocallyConstant X M) (y : Y) :
    hμ.sectionTrace hf p y = fiberTrace hf μ p y := rfl

theorem fiberTrace_map (hf : IsProperMap f) (μ : ∀ y, Weights (FiberAt f y))
    (L : M →ₗ[ℚ] N) (p : LocallyConstant X M) (y : Y) :
    fiberTrace hf μ (p.map L) y = L (fiberTrace hf μ p y) := by
  let _ := compact_fiber hf y
  exact (μ y).integrate_map L (restrictFiber f p y)

theorem fiberTrace_lift (hf : IsProperMap f) (μ : ∀ y, Weights (FiberAt f y))
    (L : M →ₗ[ℚ] N) (p : LocallyConstant X M) (q : Y → N) (hq : ∀ x, L (p x) = q (f x))
    (y : Y) : L (fiberTrace hf μ p y) = q y := by
  let _ := compact_fiber hf y
  have eq : restrictFiber f (p.map L) y = LocallyConstant.const _ (q y) := by
    refine DFunLike.ext _ _ fun x => ?_
    exact (hq x.val).trans (congrArg q (show f x.val = y from x.property))
  rw [← fiberTrace_map, fiberTrace, eq]
  exact (μ y).integrate_const (q y)

end
end Quadrisecants.Trace
