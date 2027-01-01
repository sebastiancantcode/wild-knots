import Quadrisecants.MeshComplex
import Quadrisecants.MeshSplit
import Quadrisecants.GridSupportIterate
import Quadrisecants.LiftedSplitDegree

/-!
# The dyadic chain complex on open subsets of three-space

The geometric support becomes constant after the first compatible
stage. Splitting at a finer level realizes the open-cover property.
-/

namespace Quadrisecants.LiftedSplit.Grid
open Mesh Set Filter
noncomputable section

variable {A : Type*}

def supportSubgroup (C : A → Set Space) (U : Set Space) : AddSubgroup (A →₀ ℤ) where
  carrier := {w | SupportedIn C U w}
  zero_mem' := fun _ ne => (ne rfl).elim
  add_mem' := fun h k => SupportedIn.add h k
  neg_mem' := fun h => SupportedIn.neg h

def cellSupports (C : ℕ → A → Set Space) (r : (A →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ))
    (same : ∀ n w, chainSupport (C (n+1)) (r w) = chainSupport (C n) w)
    (comp : ∀ n i, IsCompact (C n i)) (inside : ∀ n i, ∃ p, C n i ⊆ cell n p) :
    Mesh.Supports Space (Mesh.Limit (A →₀ ℤ)) := by
  let B (U : Set Space) (n : ℕ) := supportSubgroup (C n) U
  have st (U : Set Space) : Mesh.Stable r.toAddMonoidHom (B U) := by
    intro n w hw
    change SupportedIn (C (n+1)) U (r w)
    rw [supportedIn_iff,same]
    exact (supportedIn_iff w).mp hw
  refine ⟨fun U => chains r.toAddMonoidHom (B U),?_,?_,?_,?_⟩
  · intro U V h
    exact chains_mono (fun n _ hw => SupportedIn.mono hw h)
  · intro U V z hu hv
    apply chains_inter _ hu hv
    intro n w h k
    exact fun i hi => subset_inter (h i hi) (k i hi)
  · intro U V ou ov z h
    refine chains_split (st U) (st V) ?_ h
    intro f hf
    filter_upwards [eventually_split_support C r same comp inside ou ov f hf] with n he
    obtain ⟨a,b,ha,hb,ab⟩ := he
    exact ⟨a,ha,b,hb,ab⟩
  · rintro U _ _ ⟨f,rfl,hf⟩
    obtain ⟨m,hm⟩ := eventually_atTop.mp hf
    have eq := chainSupport_eventually C r same (f := f) (m := m)
      (fun n hn => (hm n hn).1)
    refine ⟨_,(supportedIn_iff _).mp (show SupportedIn (C m) U (f m) from (hm m le_rfl).2),
      compact_chainSupport (comp m) _,f,rfl,?_⟩
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨(hm n hn).1,(supportedIn_iff _).mpr (eq n hn).subset⟩

def cubeSupports := cellSupports cell refineCube chainSupport_refineCube cell_compact
  (fun _ p => ⟨p,Subset.rfl⟩)

def faceSupports := cellSupports faceCell refineFace chainSupport_refineFace faceCell_compact
  (fun n f => ⟨f.2,faceCell_cell n f⟩)

def edgeSupports := cellSupports edgeCell refineEdge chainSupport_refineEdge edgeCell_compact
  (fun n e => ⟨e.2,edgeCell_cell n e⟩)

end
end Quadrisecants.LiftedSplit.Grid
