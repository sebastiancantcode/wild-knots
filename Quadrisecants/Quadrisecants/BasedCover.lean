import Quadrisecants.BasedFrame
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! On simply connected charts one can choose coherent base paths.
Normalization at the basepoint makes all later loop formulas exact. -/

namespace Quadrisecants.Trace.BasedFrame

open Set Path.Homotopic.Quotient

variable {Y ι : Type*} [TopologicalSpace Y] {U : Set Y}

private theorem path_eq (hs : IsSimplyConnected U) {x y : Y}
    (p q : Path x y) (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) :
    Path.Homotopic.Quotient.mk p = .mk q := by
  let _ := hs.simplyConnectedSpace
  let a : U := ⟨x,p.source ▸ hp 0⟩
  let b : U := ⟨y,p.target ▸ hp 1⟩
  let lift (r : Path x y) (hr : ∀ t, r t ∈ U) : Path a b :=
    { toFun := fun t => ⟨r t,hr t⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  exact Path.Homotopic.Quotient.eq.mpr
    ((SimplyConnectedSpace.paths_homotopic (lift p hp) (lift q hq)).map
      ⟨Subtype.val,continuous_subtype_val⟩)

variable [PathConnectedSpace Y]

private theorem base_paths (o : Y) (hs : IsSimplyConnected U) :
    ∃ r : ∀ x : Y, Path.Homotopic.Quotient o x, r o = .refl o ∧
      ∀ {x y} (p : Path x y), (∀ t, p t ∈ U) → (r x).trans (.mk p) = r y := by
  classical
  obtain ⟨b,_,h⟩ := hs.isPathConnected
  let v : ∀ x : Y, Path b x := fun x =>
    if hx : x ∈ U then (h hx).somePath else PathConnectedSpace.somePath b x
  have hv (x) (hx : x ∈ U) : ∀ t, v x t ∈ U := by
    rw [show v x = (h hx).somePath from dite_eq_left hx]
    exact (h hx).somePath_mem
  let s (x : Y) := Path.Homotopic.Quotient.mk (v x)
  refine ⟨fun x => (s o).symm.trans (s x), symm_trans (s o), ?_⟩
  intro x y p hp
  have hx : x ∈ U := p.source ▸ hp 0
  have hy : y ∈ U := p.target ▸ hp 1
  have he : (s x).trans (.mk p) = s y := by
    unfold s
    rw [← mk_trans]
    apply path_eq hs _ _ _ (hv y hy)
    apply range_subset_iff.mp
    rw [Path.trans_range]
    exact union_subset (range_subset_iff.mpr (hv x hx)) (range_subset_iff.mpr hp)
  exact (trans_assoc _ _ _).trans (congrArg _ he)

theorem exists_frame (o : Y) (V : ι → Set Y) (hs : ∀ i, IsSimplyConnected (V i)) :
    Nonempty (BasedFrame o V) := by
  choose r hr using fun i => base_paths o (hs i)
  exact ⟨⟨r,fun i => (hr i).1,fun i => (hr i).2⟩⟩

end Quadrisecants.Trace.BasedFrame
