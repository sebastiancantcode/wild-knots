import Quadrisecants.BoundaryGridStart
import Quadrisecants.BoundaryGridStage
import Quadrisecants.BoundaryGridGlue
import Quadrisecants.ContactFreeExhaustion
import Mathlib.Topology.Compactness.SigmaCompact

/-! A nested sequence of finite disjoint disk families gives a cofinal
exhaustion. Its first piece is simply connected, and all subsequent
inclusions reduce to adjoining the individual holed disks. -/
namespace Quadrisecants.BoundaryGrid
open Set ContactFree
noncomputable section

universe u

namespace Stage
variable {S : Type u} [TopologicalSpace S] {K : Set S}

def coordinates (D : Stage K) : D.region ≃ₜ D.piece where
  toFun x := ⟨⟨x.val,D.off x.property⟩,x.property⟩
  invFun x := ⟨x.val.val,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

theorem piece_adds {D E : Stage K} (h : D.Refines E) (a : Adds E.region D.region) :
    Adds E.piece D.piece := by
  intro s x
  have e := Adjoins.of_homeo (ContinuousMap.inclusion h.region_mono)
    (ContinuousMap.inclusion s) E.coordinates D.coordinates (fun _ => rfl)
    (E.coordinates.symm x) (a _ _)
  rw [E.coordinates.apply_symm_apply] at e
  exact e
end Stage

variable {S : Type u} [MetricSpace S] [CompactSpace S] [LocallyPathConnectedSpace S]
  [PathConnectedSpace S] {K : Set S}

structure Sequence (o : ↥Kᶜ) where
  stage : ℕ → Stage K
  initial : IsSimplyConnected (stage 0).piece
  first : o ∈ (stage 0).piece
  step : ∀ n, (stage (n+1)).Refines (stage n)
  covers : ∀ C : Set ↥Kᶜ, IsCompact C → ∃ n, C ⊆ (stage n).piece

theorem sequence (charts : ∀ w : S, Nonempty (({w}ᶜ : Set S) ≃ₜ ℂ))
    (h : Face.DiskTheorem S) (hk : IsCompact K) (ne : K.Nonempty)
    (pc : IsPathConnected Kᶜ) (o : ↥Kᶜ) : Nonempty (Sequence o) := by
  let _ := hk.isClosed.isOpen_compl.locallyCompactSpace
  let C := CompactExhaustion.choice ↥Kᶜ
  obtain ⟨D,b,i⟩ := start charts h hk ne o
  choose f ref cover using fun (n : ℕ) (E : Stage K) =>
    E.refine_away charts h hk ne pc ((C.isCompact n).image continuous_subtype_val)
      (fun _ ⟨x,_,eq⟩ => eq ▸ x.property)
  let d : ℕ → Stage K := Nat.rec (motive := fun _ => Stage K) D f
  refine ⟨⟨d,i,b,fun n => ref n (d n),?_⟩⟩
  intro L hL
  obtain ⟨n,hn⟩ := C.exists_superset_of_isCompact hL
  exact ⟨n+1,fun x hx => cover n (d n) (mem_image_of_mem Subtype.val (hn hx))⟩

namespace Sequence
variable {o : ↥Kᶜ} (q : Sequence o)

def exhaustion : Exhaustion ↥Kᶜ o where
  piece n := (q.stage n).piece
  base n := monotone_nat_of_le_succ (f := fun n => (q.stage n).piece)
    (fun m => (q.step m).piece_mono) (Nat.zero_le n) q.first
  mono := monotone_nat_of_le_succ fun m => (q.step m).piece_mono
  covers := q.covers

omit [CompactSpace S] in
theorem free (holed : ∀ n, (q.stage (n+1)).Holed (q.stage n)) :
    ∃ T : Type u, Nonempty (FundamentalGroup ↥Kᶜ o ≃* FreeGroup T) := by
  apply q.exhaustion.free
  · let _ : SimplyConnectedSpace (q.exhaustion.piece 0) := q.initial.simplyConnectedSpace
    exact inferInstanceAs (Subsingleton
      (FundamentalGroup (q.exhaustion.piece 0) (q.exhaustion.pt 0)))
  · intro n
    exact Stage.piece_adds (q.step n) ((q.step n).adds (holed n))
      (q.exhaustion.mono (Nat.le_succ n)) (q.exhaustion.pt n)

end Sequence
end
end Quadrisecants.BoundaryGrid
