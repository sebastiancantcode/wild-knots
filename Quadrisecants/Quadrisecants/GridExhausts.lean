import Quadrisecants.LiftedSplitFineness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Compact sets with connected exterior

Take the component of the exterior of a thickened compact set
containing the whole complement of the region. Filling in the other
components leaves the prescribed compact set in the interior.
-/
namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set Metric
noncomputable section

theorem exhausts_of_bounded {W B : Set Space} (op : IsOpen W)
    (sub : W ⊆ B) (cb : IsCompact B) (conn : IsConnected Wᶜ) : Exhausts W := by
  intro D hd s
  obtain ⟨V,ov,dv,vw,_⟩ := exists_open_between_and_isCompact_closure hd op s
  obtain ⟨p,hp⟩ := conn.nonempty
  let T := connectedComponentIn (closure V)ᶜ p
  have ot : IsOpen T := isClosed_closure.isOpen_compl.connectedComponentIn
  have tw : Tᶜ ⊆ W := compl_subset_comm.mp
    (conn.isPreconnected.subset_connectedComponentIn hp (compl_subset_compl.mpr vw))
  refine ⟨Tᶜ,cb.of_isClosed_subset ot.isClosed_compl (tw.trans sub),?_,tw,?_⟩
  · rw [compl_compl]
    exact isPreconnected_connectedComponentIn
  · apply dv.trans
    apply interior_maximal _ ov
    exact fun _ h ht => connectedComponentIn_subset _ _ ht (subset_closure h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {L : Set E} {R : ℝ}

theorem ball_exterior (hd : Module.finrank ℝ E = 3) (pos : 0 < R) {p : E}
    (hp : p ∉ ball (0 : E) R) : IsPreconnected (ball (0 : E) R)ᶜ := by
  have pne : p ≠ 0 := fun h => hp (h.symm ▸ mem_ball_self pos)
  let u := ‖p‖⁻¹ • p
  have nu : ‖u‖ = 1 := by
    simp [u,norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr pne)]
  let f : ℝ → E := fun t => t • u
  have nf (t : ℝ) (ht : R ≤ t) : dist (f t) 0 = t := by
    rw [dist_zero_right]
    simp [f,norm_smul,nu,abs_of_pos (pos.trans_le ht)]
  let T := f '' Ici R
  have tc : IsPreconnected T := isPreconnected_Ici.image f
    (continuous_id.smul continuous_const).continuousOn
  apply isPreconnected_of_forall (f R)
  intro y hy
  have h : R ≤ dist y 0 := not_lt.mp hy
  let S := sphere (0 : E) (dist y 0)
  have sc : IsPreconnected S := (isConnected_sphere
    (Module.one_lt_rank_of_one_lt_finrank (by rw [hd]; norm_num)) 0 dist_nonneg).isPreconnected
  refine ⟨T ∪ S,union_subset ?_ ?_,Or.inl (mem_image_of_mem f (mem_Ici.mpr le_rfl)),Or.inr rfl,
    tc.union' ⟨_,mem_image_of_mem f (mem_Ici.mpr h),nf _ h⟩ sc⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact not_lt.mpr (le_trans ht (nf t ht).symm.le)
  · intro z hz
    exact not_lt.mpr (h.trans_eq (mem_sphere.mp hz).symm)

theorem exhausts_cut [FiniteDimensional ℝ E] (hd : Module.finrank ℝ E = 3) (pos : 0 < R)
    (e : E ≃L[ℝ] Space) (cl : IsClosed L) (pc : IsPreconnected L) {p : E} (pl : p ∈ L)
    (out : p ∉ ball (0:E) R) : Exhausts (e.symm ⁻¹' (ball (0:E) R \ L)) := by
  refine exhausts_of_bounded ((isOpen_ball.sdiff cl).preimage e.symm.continuous)
    (preimage_mono (sdiff_subset.trans ball_subset_closedBall))
    (e.symm.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (0:E) R)) ?_
  change IsConnected (e.symm.toHomeomorph ⁻¹' (ball (0:E) R \ L)ᶜ)
  apply e.symm.toHomeomorph.isConnected_preimage.mpr
  rw [compl_sdiff]
  exact ⟨⟨p,Or.inl pl⟩,pc.union' ⟨p,pl,out⟩ (ball_exterior hd pos out)⟩

end
end Quadrisecants.LiftedSplit.Grid.Twist
