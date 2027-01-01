import Quadrisecants.BoundaryGridConnected
import Quadrisecants.ContactFreeCollar

/-! Moving from one finite stage to a refinement amounts to adjoining
the individual holed disks, one at a time. -/
namespace Quadrisecants.BoundaryGrid
open Set Metric ContactFree VanKampen
noncomputable section

universe u
variable {S : Type u} [TopologicalSpace S]

def Adds (U V : Set S) : Prop :=
  ∀ (s : U ⊆ V) (x : U), Adjoins (FundamentalGroup.map (ContinuousMap.inclusion s) x)

private theorem Adds.refl (U : Set S) : Adds U U := by
  intro s x
  apply Adjoins.of_bijective
  have e : FundamentalGroup.map (ContinuousMap.inclusion s) x =
      MonoidHom.id (FundamentalGroup U x) := by
    apply MonoidHom.ext
    rintro ⟨p⟩
    induction p using Path.Homotopic.Quotient.ind
    rfl
  rw [e]
  exact Function.bijective_id

private theorem Adds.trans {U V W : Set S} (a : Adds U V) (b : Adds V W)
    (uv : U ⊆ V) (vw : V ⊆ W) : Adds U W := by
  intro _ x
  exact Adjoins.map_comp (b vw _) (a uv x)

private theorem Adds.glue {A T W : Set S} (C : CollarCover A W T)
    (h : Adds (A ∩ W) (T ∩ W)) : Adds A T := by
  obtain ⟨x,hx,hw⟩ := C.meet.nonempty
  exact fun _ => C.adjoins_of_right hx hw (h _ _)

namespace Stage

variable {K : Set S} {D E : Stage K}

def collar (E : Stage K) (j : E.ι) := (E.disk j).f '' ball 0 1

theorem collar_outer (E : Stage K) (j : E.ι) : E.collar j ⊆ (E.disk j).outer :=
  image_mono ball_subset_closedBall

theorem open_collar (E : Stage K) (j : E.ι) : IsOpen (E.collar j) :=
  (E.disk j).opened _ Subset.rfl isOpen_ball

theorem overlap (E : Stage K) (j : E.ι) :
    E.region ∩ E.collar j = E.collar j ∩ (E.disk j).coreᶜ := by
  ext x
  constructor
  · exact fun hx => ⟨hx.2,fun h => hx.1 (mem_iUnion.mpr ⟨j,h⟩)⟩
  · rintro ⟨hx,hj⟩
    refine ⟨?_,hx⟩
    intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    by_cases eq : j = i
    · exact hj (eq.symm ▸ hi)
    · exact disjoint_left.mp (E.disjoint eq) (E.collar_outer j hx) ((E.disk i).core_outer hi)

def Holed (D E : Stage K) : Prop :=
  ∀ j : E.ι, ∀ s : E.collar j ∩ (E.disk j).coreᶜ ⊆ D.region ∩ E.collar j,
    IsPathConnected (D.region ∩ E.collar j) ∧
    ∀ x : ↥(E.collar j ∩ (E.disk j).coreᶜ),
      Adjoins (FundamentalGroup.map (ContinuousMap.inclusion s) x)

theorem Refines.adds [T2Space S] [LocallyPathConnectedSpace S] [PathConnectedSpace S]
    (h : D.Refines E) (holed : D.Holed E) : Adds E.region D.region := by
  classical
  let U (F : Finset E.ι) := E.region ∪ ⋃ i ∈ F, D.region ∩ E.collar i
  have le (F : Finset E.ι) : U F ⊆ D.region :=
    union_subset h.region_mono (iUnion₂_subset fun _ _ => inter_subset_left)
  have all (F : Finset E.ι) : IsOpen (U F) ∧ IsPathConnected (U F) ∧ Adds E.region (U F) := by
    induction F using Finset.induction_on with
    | empty =>
      rw [show U ∅ = E.region by simp [U]]
      exact ⟨E.open_region,E.connected,Adds.refl _⟩
    | @insert j F hj ih =>
      have old : U F ∩ E.collar j = E.collar j ∩ (E.disk j).coreᶜ := by
        rw [← E.overlap]
        refine Subset.antisymm ?_ (fun _ hx => ⟨Or.inl hx.1,hx.2⟩)
        rintro x ⟨hx,hj'⟩
        rcases hx with a|b
        · exact ⟨a,hj'⟩
        obtain ⟨i,hi,_,hw⟩ := mem_iUnion₂.mp b
        exact (disjoint_left.mp (E.disjoint (show i ≠ j from fun eq => hj (eq ▸ hi)))
          (E.collar_outer i hw) (E.collar_outer j hj')).elim
      have into : E.collar j ∩ (E.disk j).coreᶜ ⊆ D.region ∩ E.collar j := by
        rw [← E.overlap]
        exact fun _ hx => ⟨h.region_mono hx.1,hx.2⟩
      obtain ⟨right,ad⟩ := holed j into
      have step : U (insert j F) = U F ∪ (D.region ∩ E.collar j) := by
        simp [U,union_comm,union_left_comm]
      have sub : U F ⊆ U (insert j F) := step.symm ▸ subset_union_left
      have new : U (insert j F) ∩ E.collar j = D.region ∩ E.collar j := by
        refine Subset.antisymm (fun _ hx => ⟨le _ hx.1,hx.2⟩) ?_
        rw [step]
        exact fun _ hx => ⟨Or.inr hx,hx.2⟩
      have pc : IsPathConnected (U F ∩ E.collar j) := old.symm ▸ (E.disk j).annulus
      have cv : U (insert j F) ⊆ U F ∪ E.collar j := by
        rw [step]
        exact union_subset_union_right _ inter_subset_right
      have C : CollarCover (U F) (E.collar j) (U (insert j F)) :=
        ⟨ih.1,E.open_collar j,sub,cv,ih.2.1,by rw [new]; exact right,pc⟩
      have a : Adds (U F ∩ E.collar j) (U (insert j F) ∩ E.collar j) := by
        rw [old,new]
        exact fun _ => ad
      refine ⟨?_,?_,ih.2.2.trans (Adds.glue C a) subset_union_left sub⟩
      · rw [step]
        exact ih.1.union (D.open_region.inter (E.open_collar j))
      · rw [step]
        obtain ⟨x,hx,hw⟩ := pc.nonempty
        exact ih.2.1.union right ⟨x,hx,le F hx,hw⟩
  let _ := Fintype.ofFinite E.ι
  have eq : U Finset.univ = D.region := by
    refine Subset.antisymm (le _) ?_
    intro x hx
    by_cases e : x ∈ ⋃ i, (E.disk i).core
    · obtain ⟨i,hi⟩ := mem_iUnion.mp e
      exact Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_univ i,hx,
        image_mono (closedBall_subset_ball (E.disk i).lt) hi⟩)
    · exact Or.inl e
  rw [← eq]
  exact (all _).2.2

end Stage
end
end Quadrisecants.BoundaryGrid
