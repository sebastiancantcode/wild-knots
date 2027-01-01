import Quadrisecants.AffinePathInduction
import Quadrisecants.TraceCharts
import Mathlib.Topology.Homotopy.Lifting

/-!
# Parallel transport from locally constant coordinate changes

Give the model fiber the discrete topology and glue a covering space.
The endpoint of its lifted path, taken in the requested chart, gives
transport on path classes. The transport is characterized by its
effect on chart changes, composition and paths in a single chart.
-/

namespace Quadrisecants.Trace

open Set Filter unitInterval
open scoped Topology
noncomputable section

/-- A local system in coordinates. The transition `c i j` changes
coordinates from chart `j` to chart `i`. Its value at each individual
vector is locally constant, even for infinite model fibers. -/
structure System {Y ι M : Type*} [TopologicalSpace Y] (U : ι → Set Y)
    (c : ι → ι → Y → M → M) : Prop where
  opens : ∀ i, IsOpen (U i)
  cover : ∀ y, ∃ i, y ∈ U i
  parallel : ∀ i j v, Parallel (U i ∩ U j) (fun y => c i j y v)
  self : ∀ i y, y ∈ U i → ∀ v, c i i y v = v
  comp : ∀ i j k y, y ∈ U i → y ∈ U j → y ∈ U k → ∀ v, c i j y (c j k y v) = c i k y v

namespace System

variable {Y ι M : Type*} [TopologicalSpace Y] {U : ι → Set Y}
  {c : ι → ι → Y → M → M} (H : System U c) {x y z : Y}

section Discrete

variable [TopologicalSpace M] [DiscreteTopology M]

include H in
private theorem continuous_change (i j : ι) :
    ContinuousOn (fun p : Y × M => c j i p.1 p.2) ((U i ∩ U j) ×ˢ univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let D := ↥((U i ∩ U j) ×ˢ (univ : Set M))
  let f : D → ↥(U j ∩ U i) := fun p => ⟨p.val.1, p.property.1.2, p.property.1.1⟩
  have hf : Continuous f := continuous_subtype_val.fst.subtype_mk _
  have hg : IsLocallyConstant (fun p : D => p.val.2) :=
    (IsLocallyConstant.iff_continuous _).mpr continuous_subtype_val.snd
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).mpr ?_)
  intro p
  have hc : IsLocallyConstant (fun y : ↥(U j ∩ U i) => c j i y.val p.val.2) :=
    H.parallel j i p.val.2
  filter_upwards [hg.eventually_eq p, (hc.comp_continuous hf).eventually_eq p] with q hq he
  change c j i q.val.1 q.val.2 = c j i p.val.1 p.val.2
  rw [show q.val.2 = p.val.2 from hq]
  exact he

private def core : FiberBundleCore ι Y M where
  baseSet := U
  isOpen_baseSet := H.opens
  indexAt y := (H.cover y).choose
  mem_baseSet_at y := (H.cover y).choose_spec
  coordChange i j := c j i
  coordChange_self := H.self
  continuousOn_coordChange := H.continuous_change
  coordChange_comp i j k y h := H.comp k j i y h.2 h.1.2 h.1.1

private theorem covering : IsCoveringMap H.core.proj :=
  FiberBundle.isCoveringMap (F := M) (E := H.core.Fiber)

private def put (i : ι) (x : Y) (v : M) : H.core.TotalSpace :=
  ⟨x, c (H.core.indexAt x) i x v⟩

private def read (i : ι) (e : H.core.TotalSpace) : M :=
  c i (H.core.indexAt e.1) e.1 e.2

private theorem read_put {i j} (hi : x ∈ U i) (hj : x ∈ U j) (v : M) :
    H.read j (H.put i x v) = c j i x v :=
  H.comp j _ i x hj (H.core.mem_baseSet_at x) hi v

private def start (i : ι) (x : Y) (v : M) : ↥(H.core.proj ⁻¹' {x}) :=
  ⟨H.put i x v, rfl⟩

private theorem start_read {i} (hi : x ∈ U i) (e : ↥(H.core.proj ⁻¹' {x})) :
    H.start i x (H.read i e.val) = e := by
  obtain ⟨⟨y, w⟩, h⟩ := e
  change y = x at h
  subst y
  have hm : x ∈ U (H.core.indexAt x) := H.core.mem_baseSet_at x
  have hw : c (H.core.indexAt x) i x (c i (H.core.indexAt x) x w) = w :=
    (H.comp _ i _ x hm hi hm w).trans (H.self _ x hm w)
  exact Subtype.ext (congrArg (fun v : M => (⟨x,v⟩ : H.core.TotalSpace)) hw)

private theorem monodromy_chart (p : Path x y) {i} (hp : ∀ t, p t ∈ U i) (v : M) :
    (H.covering.monodromy (.mk p) (H.start i x v)).val = H.put i y v := by
  let f := (H.core.localTriv i).toOpenPartialHomeomorph.symm
  have cont : Continuous (fun t => H.put i (p t) v) :=
    f.continuousOn.comp_continuous (p.continuous.prodMk continuous_const)
      (fun t => (H.core.mem_localTriv_target i (p t,v)).mpr (hp t))
  let l : C(I, H.core.TotalSpace) := ⟨_, cont⟩
  have hz : l 0 = (H.start i x v).val := congrArg (fun z => H.put i z v) p.source
  exact (H.covering.monodromy_eq_apply_one (γ := p) (Γ := l) rfl hz).trans
    (congrArg (fun z => H.put i z v) p.target)

end Discrete

/-- Transport along a path class with independent endpoint charts. -/
def transport (p : Path.Homotopic.Quotient x y) {i j} (_hi : x ∈ U i) (_hj : y ∈ U j)
    (v : M) : M :=
  letI : TopologicalSpace M := ⊥
  letI : DiscreteTopology M := ⟨rfl⟩
  H.read j (H.covering.monodromy p (H.start i x v)).val

theorem transport_refl {i j} (hi : x ∈ U i) (hj : x ∈ U j) (v : M) :
    H.transport (.refl x) hi hj v = c j i x v := by
  let _ : TopologicalSpace M := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  unfold transport
  rw [H.covering.monodromy_refl]
  exact H.read_put hi hj v

theorem transport_trans (p : Path.Homotopic.Quotient x y)
    (r : Path.Homotopic.Quotient y z) {i j k} (hi : x ∈ U i) (hj : y ∈ U j)
    (hk : z ∈ U k) (v : M) :
    H.transport (p.trans r) hi hk v = H.transport r hj hk (H.transport p hi hj v) := by
  let _ : TopologicalSpace M := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  unfold transport
  rw [H.covering.monodromy_trans_apply, H.start_read hj]

theorem transport_chart (p : Path x y) {i} (hi : x ∈ U i) (hj : y ∈ U i)
    (hp : ∀ t, p t ∈ U i) (v : M) : H.transport (.mk p) hi hj v = v := by
  let _ : TopologicalSpace M := ⊥
  let _ : DiscreteTopology M := ⟨rfl⟩
  unfold transport
  rw [H.monodromy_chart p hp, H.read_put hj hj, H.self i y hj]

end System
end
end Quadrisecants.Trace
