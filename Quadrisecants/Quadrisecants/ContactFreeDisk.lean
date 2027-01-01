import Quadrisecants.ContactFreeBijection
import Quadrisecants.BoundaryGridConnected
import Quadrisecants.PuncturedFreeRadial

/-! In a disk chart the inclusion from an annulus into a punctured
disk induces a bijective map on fundamental groups. -/

namespace Quadrisecants.BoundaryGrid.Disk
open Set Metric ContactFree VanKampen PuncturedFree
noncomputable section
universe u
variable {S : Type u} [TopologicalSpace S] (D : Disk S)

def patch : Set S := D.f '' ball 0 1
def center : S := D.f 0

theorem patch_outer : D.patch ⊆ D.outer := image_mono ball_subset_closedBall
theorem core_patch : D.core ⊆ D.patch := image_mono (closedBall_subset_ball D.lt)
theorem center_core : D.center ∈ D.core := ⟨0,mem_closedBall_self D.pos.le,rfl⟩
theorem open_patch : IsOpen D.patch := D.opened _ Subset.rfl isOpen_ball
theorem connected_patch : IsPathConnected D.patch :=
  ((convex_ball (0 : ℂ) 1).isPathConnected ⟨0,mem_ball_self zero_lt_one⟩).image'
    (D.cont.mono ball_subset_closedBall)

variable {W Z : Set ℂ} {A B : Set S}

def chart (op : IsOpen W) (hw : W ⊆ ball (0 : ℂ) 1) (e : D.f '' W = A) : W ≃ₜ A := by
  have inj : InjOn D.f W := D.inj.mono (hw.trans ball_subset_closedBall)
  let f : W → A := fun z => ⟨D.f z,e.subset (mem_image_of_mem D.f z.property)⟩
  have h : Function.Bijective f := by
    refine ⟨fun x y he => Subtype.ext (inj x.property y.property (congrArg Subtype.val he)),?_⟩
    intro x
    obtain ⟨z,hz,eq⟩ := e.symm.subset x.property
    exact ⟨⟨z,hz⟩,Subtype.ext eq⟩
  have c : Continuous f := (D.cont.mono (hw.trans ball_subset_closedBall)).domRestrict.subtype_mk _
  have o : IsOpenMap f := by
    intro U hu
    have eq : f '' U = (Subtype.val : A → S) ⁻¹' (D.f '' ((Subtype.val : W → ℂ) '' U)) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩
        exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨_,⟨z,hz,rfl⟩,e'⟩
        exact ⟨z,hz,Subtype.ext e'⟩
    rw [eq]
    exact (D.opened ((Subtype.val : W → ℂ) '' U) (fun _ ⟨z,_,e'⟩ => e' ▸ hw z.property)
      (op.isOpenMap_subtype_val _ hu)).preimage continuous_subtype_val
  exact (Equiv.ofBijective f h).toHomeomorphOfContinuousOpen c o

theorem chart_loops (ow : IsOpen W) (oz : IsOpen Z) (i : W ⊆ Z)
    (hz : Z ⊆ ball (0 : ℂ) 1) (e : D.f '' W = A) (d : D.f '' Z = B)
    (s : A ⊆ B) (hi : SameLoops i) : SameLoops s := by
  intro x
  let a := D.chart ow (i.trans hz) e
  let b := D.chart oz hz d
  obtain ⟨x,rfl⟩ := a.surjective x
  refine bijective_square (induced a.toHomotopyEquiv x).toEquiv
    (induced b.toHomotopyEquiv (Set.inclusion i x)).toEquiv ?_ (hi x)
  rintro ⟨p⟩
  induction p using Path.Homotopic.Quotient.ind
  rfl

theorem chart_adjoins (ow : IsOpen W) (oz : IsOpen Z) (i : W ⊆ Z)
    (hz : Z ⊆ ball (0 : ℂ) 1) (e : D.f '' W = A) (d : D.f '' Z = B)
    (s : A ⊆ B) (hi : ∀ x : W, Adjoins (FundamentalGroup.map (ContinuousMap.inclusion i) x))
    (x : A) : Adjoins (FundamentalGroup.map (ContinuousMap.inclusion s) x) := by
  let a := D.chart ow (i.trans hz) e
  let b := D.chart oz hz d
  obtain ⟨x,rfl⟩ := a.surjective x
  refine Adjoins.of_square_small (induced a.toHomotopyEquiv x)
    (induced b.toHomotopyEquiv (Set.inclusion i x)) ?_ (hi x)
  rintro ⟨p⟩
  induction p using Path.Homotopic.Quotient.ind
  rfl

theorem image_sdiff (hw : W ⊆ ball (0 : ℂ) 1) :
    D.f '' (ball 0 1 \ W) = D.patch \ D.f '' W := by
  ext x
  constructor
  · rintro ⟨z,⟨hz,nz⟩,rfl⟩
    refine ⟨⟨z,hz,rfl⟩,?_⟩
    rintro ⟨w,hw',eq⟩
    exact nz ((D.inj (ball_subset_closedBall (hw hw')) (ball_subset_closedBall hz) eq) ▸ hw')
  · rintro ⟨⟨z,hz,rfl⟩,hn⟩
    exact ⟨z,⟨hz,fun h => hn (mem_image_of_mem _ h)⟩,rfl⟩

theorem image_annulus : D.f '' (ball 0 1 \ closedBall 0 D.r) = D.patch ∩ D.coreᶜ :=
  D.image_sdiff (closedBall_subset_ball D.lt)

theorem image_punctured : D.f '' (ball 0 1 \ closedBall 0 0) = D.patch \ {D.center} := by
  rw [D.image_sdiff (closedBall_subset_ball zero_lt_one),closedBall_zero,image_singleton]
  rfl

theorem punctured_connected : IsPathConnected (D.patch \ {D.center}) := by
  let P : Shell (ball (0 : ℂ) 1) 0 0 :=
    ⟨convex_ball _ _,le_rfl,D.r,D.pos,
      fun _ h => mem_ball.mpr ((mem_sphere.mp h).trans_lt D.lt)⟩
  rw [← D.image_punctured]
  exact (PuncturedFree.connected P.equiv).image'
    (D.cont.mono (sdiff_subset.trans ball_subset_closedBall))

theorem punctured_loops (s : D.patch ∩ D.coreᶜ ⊆ D.patch \ {D.center}) :
    SameLoops s := by
  obtain ⟨r,hr,hr'⟩ := exists_between D.lt
  let U : Shell (ball (0 : ℂ) 1) 0 D.r :=
    ⟨convex_ball _ _,D.pos.le,r,hr,
      fun _ h => mem_ball.mpr ((mem_sphere.mp h).trans_lt hr')⟩
  let P : Shell (ball (0 : ℂ) 1) 0 0 :=
    ⟨convex_ball _ _,le_rfl,r,D.pos.trans hr,U.inside⟩
  have i : ball (0 : ℂ) 1 \ closedBall 0 D.r ⊆ ball (0 : ℂ) 1 \ closedBall 0 0 :=
    fun _ hx => ⟨hx.1,fun h => hx.2 (closedBall_subset_closedBall D.pos.le h)⟩
  refine D.chart_loops (isOpen_ball.sdiff isClosed_closedBall)
    (isOpen_ball.sdiff isClosed_closedBall) i sdiff_subset D.image_annulus D.image_punctured s ?_
  intro x
  let a := induced U.equiv x
  let b := induced P.equiv (Set.inclusion i x)
  refine bijective_square (Equiv.refl _) b.symm.toEquiv ?_ a.bijective
  intro g
  apply b.injective
  refine (b.apply_symm_apply _).trans ?_
  obtain ⟨p⟩ := g
  induction p using Path.Homotopic.Quotient.ind
  rfl

end
end Quadrisecants.BoundaryGrid.Disk
