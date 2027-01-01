import Quadrisecants.LocalLoops
import Mathlib.Topology.Subpath
import Mathlib.GroupTheory.Finiteness

/-!
# Paths subordinate to an open cover

A predicate on path classes that holds in each chart and is preserved
by concatenation holds on every path. Based loop labels let us use
this principle with unrelated paths to the basepoint.
-/

namespace Quadrisecants.FiniteCover
open Set Path.Homotopic.Quotient
noncomputable section

variable {X ι : Type*} [TopologicalSpace X] {U : ι → Set X}
    {o x y z w : X}

theorem subdivision (op : ∀ i, IsOpen (U i)) (cov : ∀ x, ∃ i, x ∈ U i)
    (P : ∀ {x y : X}, Path.Homotopic.Quotient x y → Prop)
    (piece : ∀ {x y : X} (p : Path x y) (i : ι), range p ⊆ U i → P (.mk p))
    (join : ∀ {x y z : X} (p : Path.Homotopic.Quotient x y)
      (q : Path.Homotopic.Quotient y z), P p → P q → P (p.trans q))
    (p : Path x y) : P (.mk p) := by
  obtain ⟨t,ht,mono,⟨m,hm⟩,part⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun i => (op i).preimage p.continuous)
      (fun s _ => mem_iUnion.mpr (cov (p s)))
  have step (n : ℕ) : P (.mk (p.subpath (t 0) (t n))) := by
    induction n with
    | zero =>
      obtain ⟨i,hi⟩ := cov (p (t 0))
      rw [Path.subpath_self]
      exact piece _ i (by rintro _ ⟨_,rfl⟩; exact hi)
    | succ n ih =>
      obtain ⟨i,hi⟩ := part n
      rw [← Path.Homotopic.mk_subpath_trans_mk_subpath p _ (t n) _]
      refine join _ _ ih (piece _ i ?_)
      rw [Path.range_subpath_of_le _ _ _ (mono (Nat.le_succ n))]
      exact image_subset_iff.mpr hi
  have h := step m
  rw [ht, hm m le_rfl, Path.subpath_zero_one] at h
  have cast {a b : X} (e : a = x) (f : b = y) : P (.mk (p.cast e f)) → P (.mk p) := by
    subst a b
    exact id
  exact cast _ _ h

/-- Read a path as a loop using the chosen paths from both endpoints
to the common basepoint. -/
def label (d : Path x o) (e : Path y o) (p : Path.Homotopic.Quotient x y) :
    FundamentalGroup X o :=
  FundamentalGroup.fromPath ((mk d).symm.trans (p.trans (mk e)))

theorem label_loop (d : Path x o) (g : FundamentalGroup X x) :
    label d d (FundamentalGroup.toPath g) =
      FundamentalGroup.fundamentalGroupMulEquivOfPath d g := rfl

theorem label_trans (d : Path x o) (e : Path y o) (f : Path z o)
    (p : Path.Homotopic.Quotient x y) (q : Path.Homotopic.Quotient y z) :
    label d f (p.trans q) = label e f q * label d e p := by
  have cancel (v : Path.Homotopic.Quotient y o) :
      (mk e).trans ((mk e).symm.trans v) = v := by
    rw [← trans_assoc, trans_symm, refl_trans]
  change FundamentalGroup.fromPath _ = FundamentalGroup.fromPath
    (((mk d).symm.trans (p.trans (mk e))).trans ((mk e).symm.trans (q.trans (mk f))))
  simp only [trans_assoc,cancel]

/-- Insert the backtracking path through an intermediate chart center. -/
theorem label_via (d : Path x o) (e : Path y o) (f : Path z o)
    (p : Path.Homotopic.Quotient x w) (q : Path.Homotopic.Quotient w z) (r : Path y w) :
    label d f (p.trans q) =
      label e f ((mk r).trans q) * label d e (p.trans (mk r.symm)) := by
  rw [← label_trans,mk_symm,trans_assoc,← trans_assoc (mk r).symm,symm_trans,refl_trans]

end
end Quadrisecants.FiniteCover
