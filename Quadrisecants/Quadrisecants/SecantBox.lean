import Quadrisecants.CenteredArc
import Quadrisecants.ConePatch
import Quadrisecants.ConePatchRemote
import Quadrisecants.ConeContact
import Quadrisecants.ConeFaces
import Quadrisecants.TailRegion

/-!
# A single box and a round neighborhood for all tails

The viewing arc K and the deleted arc L may differ. Only the viewing
arc is required to continue on both sides of the central parameter.
-/

namespace Quadrisecants.Family
open Set Metric Local Wild Face
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K L U : Set E}

structure SecantBox (A : ParamArc L) (U : Set E) where
  K : Set E
  unmarked : marked K = ∅
  window : Window K
  coord : Coordinates window
  patch : Patch window L U
  ε : ℝ
  moving : patch.Moving ε
  B : Set E
  op : IsOpen B
  convex : Convex ℝ B
  comp : IsCompact (closure B)
  small : closure B ⊆ ball (0 : E) ε
  faces : patch.Faces B
  r : ℝ
  pos : 0 < r
  inner : closedBall (0 : E) r ⊆ B
  free : ∀ q, (faces.tailCut A q).ClearOver (Subtype.val ⁻¹' ball (0 : E) r)

namespace SecantBox
variable {A : ParamArc L} (D : SecantBox A U)

theorem zero_mem : (0 : E) ∈ D.B := D.faces.zero_mem

theorem sub_ball : D.B \ L ⊆ ball (0 : E) D.ε :=
  sdiff_subset.trans (subset_closure.trans D.small)

theorem inside : closure D.B ⊆ U := D.small.trans D.moving.contained

theorem sub : D.B ⊆ U := subset_closure.trans D.inside

theorem ball_sub : ball (0 : E) D.r ⊆ U :=
  ball_subset_closedBall.trans (D.inner.trans D.sub)

end SecantBox

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem ParamArc.box (A : ParamArc L) (V : ParamArc K)
    (h : DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    (hp : V.p ∈ Ioo V.a V.b) (hm : marked K = ∅)
    (hw : ∀ t ∈ Ioo V.a V.b, ¬FlatAt K (V.k t))
    (op : IsOpen U) (hu : (0 : E) ∈ U) (hloc : U ∩ L ⊆ K) :
    Nonempty (SecantBox A U) := by
  have hn := hw V.p hp
  rw [V.center] at hn
  obtain ⟨w,⟨c⟩⟩ := V.window h hd hp hm hn
  have one : w.C.Subsingleton := by
    by_contra hmany
    obtain ⟨f,hf,hi,hs,hdir⟩ := w.remote_of_nontrivial c hm V.zero_mem hmany
    obtain ⟨t,ht,hflat⟩ := V.flat_of_remote hf hi hs hdir
    exact hw t ht hflat
  obtain ⟨P,z,hz⟩ := w.patch_caps one A.closed A.zero_mem hm op hu hloc
  obtain ⟨ε,m⟩ := P.moving
  obtain ⟨B,ob,_,cb,s,k,⟨M⟩⟩ := P.faces_compact hd z.toLinearMap
    (fun i => (hz i).1) (fun i => (hz i).2) isOpen_ball (mem_ball_self m.size.1)
  obtain ⟨W,ow,hw',sub,free⟩ := M.common A ob
  obtain ⟨r,hr,inc⟩ := nhds_basis_closedBall.mem_iff.mp (ow.mem_nhds hw')
  refine ⟨⟨K,hm,w,c,P,ε,m,B,ob,cb,k,s,M,r,hr,inc.trans sub,fun q => ?_⟩⟩
  exact Disjoint.mono_right (preimage_mono (preimage_mono
    (ball_subset_closedBall.trans inc))) (free q)

end
end Quadrisecants.Family
