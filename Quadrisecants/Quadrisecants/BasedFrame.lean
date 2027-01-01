import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.LocallyConstant.Basic

/-! Base paths make the monodromy of a prescribed system explicit.
The group convention is function composition. The right factor
is traversed first. -/

namespace Quadrisecants.Trace

open Set Path.Homotopic.Quotient
open scoped Topology
noncomputable section

variable {Y ι κ : Type*} [TopologicalSpace Y]
  {o : Y} {U : ι → Set Y} {V : κ → Set Y}

structure BasedFrame (o : Y) (U : ι → Set Y) where
  r : ∀ (_ : ι) (x : Y), Path.Homotopic.Quotient o x
  based : ∀ i, r i o = .refl o
  along : ∀ i {x y} (p : Path x y), (∀ t, p t ∈ U i) → (r i x).trans (.mk p) = r i y

namespace BasedFrame
variable (F : BasedFrame o U) {x y z : Y}

/-- Closing a path using the chosen charts at the two endpoints. -/
def word (p : Path.Homotopic.Quotient x y) (i j : ι) : FundamentalGroup Y o :=
  FundamentalGroup.fromPath (((F.r i x).trans p).trans (F.r j y).symm)

theorem word_trans (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z)
    (i j k : ι) : F.word (p.trans q) i k = F.word q j k * F.word p i j := by
  have e := symm_trans (F.r j y)
  have cancel (a : Path.Homotopic.Quotient y o) :
      (F.r j y).symm.trans ((F.r j y).trans a) = a := by
    rw [← trans_assoc, e, refl_trans]
  unfold word
  rw [FundamentalGroup.mul_def]
  change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath
    ((((F.r i x).trans p).trans (F.r j y).symm).trans
      (((F.r j y).trans q).trans (F.r k z).symm))
  simp only [trans_assoc, cancel]

theorem word_chart (p : Path x y) (i : ι) (hp : ∀ t, p t ∈ U i) :
    F.word (.mk p) i i = 1 := by
  rw [word, F.along i p hp, trans_symm]
  rfl

theorem word_loop (p : FundamentalGroup Y o) (i j : ι) :
    F.word (FundamentalGroup.toPath p) i j = p := by
  rw [word, F.based, F.based, refl_trans]
  have e : (Path.Homotopic.Quotient.refl o).symm = .refl o := by
    simpa only [refl_trans] using trans_symm (Path.Homotopic.Quotient.refl o)
  rw [e,trans_refl]

/-- Change from chart j to chart i at a point. -/
def change (i j : ι) (x : Y) := F.word (.refl x) j i

theorem change_self (i : ι) (x : Y) : F.change i i x = 1 := by
  rw [change, word, trans_refl, trans_symm]
  rfl

theorem change_mul (i j k : ι) (x : Y) :
    F.change i j x * F.change j k x = F.change i k x := by
  rw [change, change, change, ← word_trans, refl_trans]

theorem change_along (p : Path x y) (i j : ι)
    (hp : ∀ t, p t ∈ U i ∩ U j) : F.change i j y = F.change i j x := by
  have a := F.word_trans (.mk p) (.refl y) j j i
  have b := F.word_trans (.refl x) (.mk p) j i i
  rw [trans_refl, F.word_chart _ j (fun t => (hp t).2), mul_one] at a
  rw [refl_trans, F.word_chart _ i (fun t => (hp t).1), one_mul] at b
  exact a.symm.trans b

theorem locally [LocallyPathConnectedSpace Y] (op : ∀ i, IsOpen (U i)) (i j : ι)
    {M : Type*} (v : FundamentalGroup Y o → M) :
    IsLocallyConstant (fun x : ↥(U i ∩ U j) => v (F.change i j x.val)) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun a => ?_
  have h := pathComponentIn_mem_nhds (((op i).inter (op j)).mem_nhds a.property)
  filter_upwards [(continuous_subtype_val.tendsto a).eventually h] with b hb
  obtain ⟨p,hp⟩ := hb
  exact congrArg v (F.change_along p i j hp)

def refineFrame (a : κ → ι) (h : ∀ j, V j ⊆ U (a j)) : BasedFrame o V where
  r j := F.r (a j)
  based j := F.based (a j)
  along j _ _ p hp := F.along (a j) p (fun t => h j (hp t))

end BasedFrame
end
end Quadrisecants.Trace
