import Quadrisecants.ContactFreeFilling
import Quadrisecants.BoundaryGridGlue
import Quadrisecants.PuncturedFreeMembership
import Quadrisecants.PuncturedFree

/-! A holed disk is obtained from its outer annulus by adding free
generators. Replacing every hole by its center keeps the annulus
unchanged and gives the finite-puncture model. -/

namespace Quadrisecants.BoundaryGrid
open Set Metric ContactFree
noncomputable section
universe u

variable {S : Type u} [TopologicalSpace S] {K : Set S}

theorem Disk.adjoins_punctures (d : Disk S)
    (hf : K.Finite) (hn : K.Nonempty) (sub : K ⊆ d.inner)
    (s : d.patch ∩ d.coreᶜ ⊆ d.patch \ K) (x : ↥(d.patch ∩ d.coreᶜ)) :
    Adjoins (FundamentalGroup.map (ContinuousMap.inclusion s) x) := by
  let Z := ball (0 : ℂ) d.r ∩ d.f ⁻¹' K
  have z : Z ⊆ ball (0 : ℂ) d.r := inter_subset_left
  have u := z.trans (ball_subset_ball d.lt.le)
  have e : d.f '' Z = K := by
    change d.f '' (ball 0 d.r ∩ d.f ⁻¹' K) = K
    rw [image_inter_preimage]
    exact inter_eq_right.mpr sub
  have fz : Z.Finite :=
    (show (d.f '' Z).Finite by rw [e]; exact hf).of_finite_image
      (d.inj.mono (u.trans ball_subset_closedBall))
  have nz : Z.Nonempty := image_nonempty.mp (show (d.f '' Z).Nonempty by rw [e]; exact hn)
  have image : d.f '' (ball 0 1 \ Z) = d.patch \ K := by rw [d.image_sdiff u,e]
  have i : ball (0 : ℂ) 1 \ closedBall 0 d.r ⊆ ball (0 : ℂ) 1 \ Z :=
    fun _ hx => ⟨hx.1,fun h => hx.2 (ball_subset_closedBall (z h))⟩
  exact d.chart_adjoins (isOpen_ball.sdiff isClosed_closedBall) (isOpen_ball.sdiff fz.isClosed)
    i sdiff_subset d.image_annulus image s (PuncturedFree.boundary fz nz z d.pos d.lt i) x

namespace Stage
variable [T2Space S] [LocallyPathConnectedSpace S] {D E : Stage K}

theorem Refines.holed (h : D.Refines E) : D.Holed E := by
  intro j
  let d := E.disk j
  obtain ⟨F,ne,sub,eq⟩ := h.membership j
  change D.region ∩ E.collar j = d.patch \ D.cores F at eq
  rw [eq]
  intro s
  have inside (i) (hi : i ∈ F) : (D.disk i).outer ⊆ d.patch :=
    (sub i hi).trans (d.inner_core.trans d.core_patch)
  refine ⟨D.connected_remove d.open_patch d.connected_patch F inside,?_⟩
  have hf : (D.centers F).Finite := F.finite_toSet.image _
  have hn : (D.centers F).Nonempty := by
    obtain ⟨i,hi⟩ := ne
    exact ⟨_,i,hi,rfl⟩
  have hs : D.centers F ⊆ d.inner := by
    rintro _ ⟨i,hi,rfl⟩
    exact sub i hi ((D.disk i).core_outer (D.disk i).center_core)
  have incl : d.patch \ D.cores F ⊆ d.patch \ D.centers F :=
    fun _ hx => ⟨hx.1,fun h => hx.2 (D.centers_cores F h)⟩
  have bij := D.fill_loops d.open_patch d.connected_patch F inside incl
  exact fun x => bij.cancel s x (d.adjoins_punctures hf hn hs (s.trans incl) x)

end Stage
end
end Quadrisecants.BoundaryGrid
