import Quadrisecants.FrameFace
import Quadrisecants.Essential
import Mathlib.Analysis.Convex.Contractible

/-! A signed winding sum on a finite collection of rectangular faces.
A closed family cancels every edge contribution. A single frame
over all faces makes the total vanish. -/
namespace Quadrisecants.Spin
open Set Face
noncomputable section

variable {T ι : Type*} [Fintype ι]

/-- The choices of local frames on the faces are independent.
All occurrences of an edge use the same edge vector. -/
structure Surface (T ι : Type*) where
  tile : ι → Tile
  map : ι → (ℝ × ℝ) → T
  coeff : ι → ℤ

namespace Surface

variable (S : Surface T ι) (v : T → Point)

def Closed : Prop :=
  ∀ φ : T → ℂ, (∑ i, (S.coeff i : ℝ) * turn (fun x y => φ (S.map i (x,y)))
    (S.tile i).a (S.tile i).b (S.tile i).c (S.tile i).d) = 0

structure Data where
  edge : T → Vec
  face : ι → ℝ × ℝ → Vec
  rim : ∀ i, FieldOn (v ∘ S.map i) (edge ∘ S.map i) (S.tile i).rim
  full : ∀ i, FieldOn (v ∘ S.map i) (face i) (S.tile i).carrier

variable {S v}

def Data.sum (A : S.Data v) : ℝ :=
  ∑ i, (S.coeff i : ℝ) * (S.tile i).defect (A.face i) (A.edge ∘ S.map i)

theorem Data.integral (A : S.Data v) : ∃! n : ℤ, A.sum = n * (2 * Real.pi) := by
  choose n hn using fun i => (Tile.integral (Tile.restrict (A.full i)) (A.rim i)).exists
  refine ⟨∑ i, S.coeff i * n i,?_,?_⟩
  · unfold sum
    simp only [Int.cast_sum,Int.cast_mul,Finset.sum_mul,hn,mul_assoc]
  · intro m hm
    have eq : A.sum = ((∑ i, S.coeff i * n i : ℤ) : ℝ) * (2 * Real.pi) := by
      unfold sum
      simp only [Int.cast_sum,Int.cast_mul,Finset.sum_mul,hn,mul_assoc]
    exact Int.cast_injective (α := ℝ) (mul_right_cancel₀ Real.two_pi_pos.ne' (hm.symm.trans eq))

/-- Face changes have zero turn and the change along all shared edges
cancels. In particular no compatibility of the face frames is needed. -/
theorem Closed.independent (h : S.Closed) (A B : S.Data v) : A.sum = B.sum := by
  have eq := h (fun p => phase (A.edge p) (B.edge p))
  change (∑ i, (S.coeff i : ℝ) *
    (S.tile i).defect (A.edge ∘ S.map i) (B.edge ∘ S.map i)) = 0 at eq
  rw [← add_zero A.sum,← eq]
  unfold Data.sum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add,Tile.compose (Tile.restrict (A.full i)) (A.rim i) (B.rim i),
    Tile.independent (A.full i) (B.full i) (B.rim i)]

theorem Closed.zero (h : S.Closed) (A : S.Data v) (w : T → Vec)
    (hw : ∀ i, FieldOn (v ∘ S.map i) (w ∘ S.map i) (S.tile i).carrier) :
    A.sum = 0 := by
  let B : S.Data v := ⟨w,fun i => w ∘ S.map i,fun i => Tile.restrict (hw i),hw⟩
  rw [h.independent A B]
  exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (Tile.extends_zero (hw i) (hw i))

end Surface

theorem field_exists [TopologicalSpace T] {D : Set T} (hd : IsCompact D)
    (ht : ContractibleSpace D) {v : T → Point} (hv : ContinuousOn v D)
    (hn : ∀ x ∈ D, v x ≠ 0) : ∃ w : T → Vec, FieldOn v w D := by
  classical
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hd
  let g : D → Point := fun x => v x.val
  have cg : Continuous g := hv.domRestrict
  have sec : Section g := by
    by_contra h
    exact no_extension id continuous_id g h ⟨g,cg,fun x => hn _ x.property,fun _ => rfl⟩
  obtain ⟨u,cu,hu⟩ := sec
  let w : T → Vec := fun x => if h : x ∈ D then u ⟨x,h⟩ else 0
  have val (x : D) : w x = u x := by simp [w,x.property]
  have cw : ContinuousOn w D := continuousOn_iff_continuous_domRestrict.mpr (cu.congr (fun x => (val x).symm))
  refine ⟨w,cw,hn,?_⟩
  intro x hx
  change Frame (g ⟨x,hx⟩) (w (⟨x,hx⟩ : D))
  rw [val]
  exact hu _

end
end Quadrisecants.Spin
