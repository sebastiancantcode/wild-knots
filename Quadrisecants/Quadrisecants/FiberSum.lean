import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.BigOperators

/-!
# Signed traces on compact fibers

A normalized finitely additive weight on clopens integrates locally
constant vectors. The partition formula permits repeated values and
empty pieces. Positivity of the weights is not required.
-/

namespace Quadrisecants.Trace

open Set
noncomputable section

structure Weights (X : Type*) [TopologicalSpace X] where
  mass : Set X → ℚ
  empty : mass ∅ = 0
  add : ∀ A B, IsClopen A → IsClopen B → Disjoint A B →
    mass (A ∪ B) = mass A + mass B
  total : mass univ = 1

namespace Weights

variable {X : Type*} [TopologicalSpace X] (μ : Weights X)

theorem mass_iUnion {ι : Type*} [Fintype ι] (U : ι → Set X)
    (hU : ∀ i, IsClopen (U i)) (hd : Pairwise (fun i j => Disjoint (U i) (U j))) :
    μ.mass (⋃ i, U i) = ∑ i, μ.mass (U i) := by
  classical
  have aux (s : Finset ι) : μ.mass (⋃ i ∈ s, U i) = ∑ i ∈ s, μ.mass (U i) := by
    induction s using Finset.induction_on with
    | empty => simp [μ.empty]
    | @insert i s hi ih =>
      have ho : IsClopen (⋃ j ∈ s, U j) := isClopen_biUnion_finset fun j _ => hU j
      have h : Disjoint (U i) (⋃ j ∈ s, U j) := by
        refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
        exact hd (fun he => hi (he.symm ▸ hj))
      have he : (⋃ j ∈ insert i s, U j) = U i ∪ ⋃ j ∈ s, U j := by
        ext x
        simp
      rw [he, μ.add _ _ (hU i) ho h, ih, Finset.sum_insert hi]
  simpa using aux Finset.univ

variable [CompactSpace X] {M N : Type*} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup N] [Module ℚ N]

/-- Sum the vector on each of its finitely many fibers with the prescribed weight. -/
def integrate (f : LocallyConstant X M) : M :=
  let _ := f.range_finite.fintype
  ∑ v : range f, μ.mass {x | f x = v.val} • v.val

/-- Integration can use any finite clopen partition subordinate to the
fibers of the function. An empty part may carry an arbitrary value. -/
theorem integrate_eq_sum (f : LocallyConstant X M) {ι : Type*} [Fintype ι]
    (U : ι → Set X) (c : ι → M) (hU : ∀ i, IsClopen (U i))
    (hd : Pairwise (fun i j => Disjoint (U i) (U j))) (hc : (⋃ i, U i) = univ)
    (hf : ∀ i, ∀ x ∈ U i, f x = c i) :
    μ.integrate f = ∑ i, μ.mass (U i) • c i := by
  classical
  let _ := f.range_finite.fintype
  have expand (v : range f) : μ.mass {x | f x = v.val} =
      ∑ i, μ.mass (U i ∩ {x | f x = v.val}) := by
    rw [← μ.mass_iUnion (fun i => U i ∩ {x | f x = v.val})
      (fun i => (hU i).inter (f.isLocallyConstant.isClopen_fiber _))
      (fun _ _ h => (hd h).mono inter_subset_left inter_subset_left),
      ← iUnion_inter, hc, univ_inter]
  unfold integrate
  simp_rw [expand, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases (U i).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h, μ.empty]
  let v : range f := ⟨c i, x, hf i x hx⟩
  rw [Fintype.sum_eq_single v]
  · have sub : U i ⊆ {x | f x = v.val} := fun y hy => hf i y hy
    rw [inter_eq_left.mpr sub]
  · intro w hw
    have he : U i ∩ {x | f x = w.val} = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => hw (Subtype.ext ?_)
      exact (show f y = w.val from hy.2).symm.trans (hf i y hy.1)
    rw [he, μ.empty, zero_smul]

/-- The fibers of an auxiliary locally constant function give a common
partition for every function that factors through it. -/
theorem integrate_factor {Y : Type*} (g : LocallyConstant X Y) (u : Y → M) :
    μ.integrate (g.map u) =
      let _ := g.range_finite.fintype
      ∑ y : range g, μ.mass {x | g x = y.val} • u y.val := by
  let _ := g.range_finite.fintype
  refine μ.integrate_eq_sum _ (fun y : range g => {x | g x = y.val}) (fun y => u y.val)
    (fun _ => g.isLocallyConstant.isClopen_fiber _) ?_ ?_ ?_
  · intro y z h
    exact disjoint_left.mpr fun x hy hz =>
      h (Subtype.ext ((show g x = y.val from hy).symm.trans hz))
  · exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨⟨g x, x, rfl⟩, rfl⟩
  · intro y x hx
    exact congrArg u hx

@[simp] theorem integrate_const (m : M) : μ.integrate (LocallyConstant.const X m) = m := by
  rw [μ.integrate_eq_sum (LocallyConstant.const X m) (fun _ : Unit => univ) (fun _ => m)
    (fun _ => isClopen_univ) (fun i j h => (h (Subsingleton.elim i j)).elim)
    (eq_univ_of_forall fun x => mem_iUnion.mpr ⟨(), mem_univ x⟩) (fun _ _ _ => rfl)]
  simp [μ.total]

theorem integrate_add (f g : LocallyConstant X M) :
    μ.integrate ⟨fun x => f x + g x, f.isLocallyConstant.add g.isLocallyConstant⟩ =
      μ.integrate f + μ.integrate g := by
  let h : LocallyConstant X (M × M) :=
    ⟨fun x => (f x, g x), f.isLocallyConstant.prodMk g.isLocallyConstant⟩
  change μ.integrate (h.map (fun p => p.1 + p.2)) =
    μ.integrate (h.map Prod.fst) + μ.integrate (h.map Prod.snd)
  rw [μ.integrate_factor, μ.integrate_factor, μ.integrate_factor]
  simp only [smul_add, Finset.sum_add_distrib]

theorem integrate_add_of_eq (f g h : LocallyConstant X M) (he : ∀ x, h x = f x + g x) :
    μ.integrate h = μ.integrate f + μ.integrate g := by
  rw [← μ.integrate_add]
  exact congrArg μ.integrate (DFunLike.ext _ _ he)

theorem integrate_map (L : M →ₗ[ℚ] N) (f : LocallyConstant X M) :
    μ.integrate (f.map L) = L (μ.integrate f) := by
  rw [μ.integrate_factor, integrate]
  simp only [map_sum, map_smul]

theorem integrate_smul (q : ℚ) (f : LocallyConstant X M) :
    μ.integrate (f.map (fun x => q • x)) = q • μ.integrate f :=
  μ.integrate_map (q • (LinearMap.id : M →ₗ[ℚ] M)) f

end Weights
end
end Quadrisecants.Trace
