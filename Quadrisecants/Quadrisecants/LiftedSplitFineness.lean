import Quadrisecants.LiftedSplitLocal
import Quadrisecants.LiftedSplitTrace

/-!
# A common fine grid for finitely many homotopies

For an arbitrary finite family of homotopies, enclose all their images
in the interior of a compact set with connected exterior. Fineness is
required relative to that set and to the side of each homotopy.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set Filter unitInterval
noncomputable section

def Exhausts (W : Set Space) : Prop :=
  ∀ D : Set Space, IsCompact D → D ⊆ W → ∃ K : Set Space,
    IsCompact K ∧ IsPreconnected Kᶜ ∧ K ⊆ W ∧ D ⊆ interior K

variable {x : Space} {U V W K : Set Space} {p q r : Path x x}

structure Deformation (U : Set Space) {x : Space} (p q : Path x x) where
  F : C(I × I, Space)
  left : ∀ t, F (0,t) = p t
  right : ∀ t, F (1,t) = q t
  source : ∀ t, F (t,0) = x
  target : ∀ t, F (t,1) = x
  stays : ∀ z, F z ∈ U

def sideFaces (n : ℕ) (K U : Set Space) :=
  faceSet (region n K) (regionSide n K U)

theorem faces_of_cube {n : ℕ} {b : Cube} (hb : cell n b ⊆ K ∩ U) :
    Box (sideFaces n K U) b := by
  have h (f : Face) (hf : faceCell n f ⊆ cell n b) : f ∈ sideFaces n K U :=
    ⟨⟨f, fun _ hx => (hb (hf hx)).1⟩,fun _ hx => (hb (hf hx)).2,rfl⟩
  refine ⟨fun a => h _ (faceCell_cell ..), fun a => h _ ?_⟩
  exact (faceCell_below n (a,tip (a,b))).trans (by rw [below_tip])

theorem common_mesh {A : Type*} [Finite A] (ex : Exhausts W)
    (side : A → Set Space) (op : ∀ a, IsOpen (side a)) (sub : ∀ a, side a ⊆ W)
    (F : A → C(I × I, Space)) (inside : ∀ a z, F a z ∈ side a) :
    ∃ K : Set Space, IsCompact K ∧ IsPreconnected Kᶜ ∧ K ⊆ W ∧
      ∀ᶠ n in atTop, ∀ a z, Box (sideFaces n K (side a)) (anchor n (F a z)) := by
  have compact (a) := isCompact_range (F a).continuous
  obtain ⟨K,hk,hc,hw,cov⟩ := ex (⋃ a, range (F a)) (isCompact_iUnion compact)
    (iUnion_subset fun a => range_subset_iff.mpr fun z => sub a (inside a z))
  refine ⟨K,hk,hc,hw,Filter.eventually_all.mpr fun a => ?_⟩
  have e : range (F a) ⊆ interior K ∩ side a :=
    subset_inter ((subset_iUnion _ a).trans cov) (range_subset_iff.mpr (inside a))
  obtain ⟨N,hN⟩ := cells_inside (compact a) (isOpen_interior.inter (op a)) e
  filter_upwards [eventually_ge_atTop N] with n hn
  intro z
  apply faces_of_cube
  exact (hN n hn _ ⟨F a z,mem_anchor _ _,mem_range_self z⟩).trans
    (inter_subset_inter interior_subset (Subset.refl _))

def trace (n : ℕ) (p : Path x x) := (traces_exist n p.toContinuousMap).choose

theorem trace_spec (n : ℕ) (p : Path x x) : Traces n p 0 1 (trace n p) :=
  (traces_exist n p.toContinuousMap).choose_spec

theorem Deformation.moves (D : Deformation U p q) {n : ℕ}
    (hf : ∀ z, Box (sideFaces n K U) (anchor n (D.F z))) :
    Moves (sideFaces n K U) (trace n p) (trace n q) :=
  (trace_spec n p).square (trace_spec n q) _ hf D.left D.right D.source D.target

theorem Deformation.product (D : Deformation U p (q.trans r)) {n : ℕ}
    (hf : ∀ z, Box (sideFaces n K U) (anchor n (D.F z))) :
    Moves (sideFaces n K U) (trace n p) (trace n q * trace n r) := by
  refine (D.moves hf).trans ((trace_spec n q).concat (trace_spec n r)
    (trace_spec n (q.trans r)) (fun t => ?_))
  rw [← D.right]
  exact hf _

end
end Quadrisecants.LiftedSplit.Grid.Twist
