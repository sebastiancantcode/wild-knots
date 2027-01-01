import Quadrisecants.FiniteCover
import Quadrisecants.AbelianImage

/-!
# Finite generation over a compact metric space

At each point of the compact space, a single neighborhood controls
loop images. Arbitrarily small neighborhoods with finitely many path
components in the inverse image give the finite refining cover.
-/

namespace Quadrisecants.FiniteCover
open Set Metric
noncomputable section

section Factor

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Factor the small inclusion through any map with finitely generated
image. Its image after the last map is a suitable containing group. -/
theorem small_of_factor {S : Set X} (a : C(↥S,Y)) (b : C(Y,Z)) (c : C(Z,X))
    (eq : c.comp (b.comp a) = ContinuousMap.subtypeVal S)
    (fg : ∀ y, (FundamentalGroup.map b y).range.FG) : Small S := by
  intro x hx
  let s : S := ⟨x,hx⟩
  have h (u : FundamentalGroup S s) :
      FundamentalGroup.map (c.comp (b.comp a)) s u =
      FundamentalGroup.map c (b (a s)) (FundamentalGroup.map b (a s)
        (FundamentalGroup.map a s u)) := by
    rw [Trace.fundamental_comp,Trace.fundamental_comp]
    rfl
  have grow (p : C(↥S,X)) (ep : p = c.comp (b.comp a)) :
      ∃ K : Subgroup (FundamentalGroup X (p s)), K.FG ∧
        (FundamentalGroup.map p s).range ≤ K := by
    subst p
    let B := (FundamentalGroup.map b (a s)).range
    let _ : B.FG := fg (a s)
    refine ⟨B.map (FundamentalGroup.map c (b (a s))),by infer_instance,?_⟩
    rintro _ ⟨u,rfl⟩
    exact ⟨_,⟨FundamentalGroup.map a s u,rfl⟩,(h u).symm⟩
  exact grow _ eq.symm

end Factor

variable {X ι κ : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    {U : ι → Set X} {V : κ → Set X}

/-- Pass to the path components of each small open set. -/
theorem fg_components [Finite ι] (o : X) (op : ∀ i, IsOpen (U i))
    (cov : ∀ x, ∃ i, x ∈ U i) (fin : ∀ i, Finite (ZerothHomotopy (U i)))
    (pair : ∀ i j, (U i ∩ U j).Nonempty → ∃ k, U i ∪ U j ⊆ V k)
    (small : ∀ k, Small (V k)) : Group.FG (FundamentalGroup X o) := by
  let I := Σ i : ι, ZerothHomotopy (U i)
  let _ := fin
  choose a ha using fun b : I => ZerothHomotopy.mk_surjective b.2
  let W (b : I) := pathComponentIn (U b.1) (a b).val
  have sub (b : I) : W b ⊆ U b.1 := pathComponentIn_subset
  refine fg o (U := W) (fun b => (op b.1).pathComponentIn _) ?_
    (fun b => isPathConnected_pathComponentIn (a b).property) ?_ small
  · intro x
    obtain ⟨i,h⟩ := cov x
    let x' : U i := ⟨x,h⟩
    let b : I := ⟨i,ZerothHomotopy.mk x'⟩
    refine ⟨b,?_⟩
    exact (joinedIn_iff_joined (a b).property h).mpr (Quotient.exact (ha b))
  · rintro b c ⟨x,hb,hc⟩
    obtain ⟨k,hk⟩ := pair b.1 c.1 ⟨x,sub b hb,sub c hc⟩
    exact ⟨k,(union_subset_union (sub b) (sub c)).trans hk⟩

variable {L : Type*} [PseudoMetricSpace L] [CompactSpace L]

/-- In the subspace application take the continuous map to be
the inclusion of the open complement. -/
theorem fg_of_compact (o : X) (f : X → L) (fc : Continuous f)
    (small : ∀ y : L, ∃ V : Set L, IsOpen V ∧ y ∈ V ∧ Small (f ⁻¹' V))
    (fin : ∀ y : L, ∀ ε : ℝ, 0 < ε → ∃ W : Set L, IsOpen W ∧ y ∈ W ∧
      W ⊆ ball y ε ∧ Finite (ZerothHomotopy ↥(f ⁻¹' W))) :
    Group.FG (FundamentalGroup X o) := by
  choose A opA memA ctrl using small
  have covA : univ ⊆ ⋃ y, A y := fun y _ => mem_iUnion.mpr ⟨y,memA y⟩
  obtain ⟨δ,hδ,cover⟩ := lebesgue_number_lemma_of_metric isCompact_univ opA covA
  choose W opW memW subW count using fun y => fin y (δ/2) (half_pos hδ)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover W opW
    (fun y _ => mem_iUnion.mpr ⟨y,memW y⟩)
  let U (i : s) := f ⁻¹' W i
  have cov (x : X) : ∃ i, x ∈ U i := by
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (hs (mem_univ (f x)))
    exact ⟨⟨y,hy⟩,h⟩
  have near {x z : X} {i : s} (hx : x ∈ U i) (hz : z ∈ U i) : f z ∈ ball (f x) δ := by
    apply mem_ball.mpr
    have ht := dist_triangle (f z) i.val (f x)
    rw [dist_comm i.val (f x)] at ht
    exact ht.trans_lt ((add_lt_add (mem_ball.mp (subW i.val hz))
      (mem_ball.mp (subW i.val hx))).trans_eq (add_halves δ))
  refine fg_components o (fun i : s => (opW i).preimage fc) cov (fun i => count i)
    (V := fun y => f ⁻¹' A y) ?_ ctrl
  rintro i j ⟨x,hi,hj⟩
  obtain ⟨k,hk⟩ := cover (f x) (mem_univ _)
  exact ⟨k,fun _ h => hk (h.elim (near hi) (near hj))⟩

end
end Quadrisecants.FiniteCover
