module

public import WildKnot.CutComparisonExteriorBoxes

@[expose] public section

/-!
# Bounded angular charts on arbitrary axis domains

For a local axis, extend continuity up to the compact union of closed
balls and take a finite subcover. For a relabeled vertical axis, a half
space through the axis misses an entire ray. Its image therefore still
misses a point after any homeomorphism of the angular circle.
-/

namespace WildKnot.Energy.ConvexCover
noncomputable section
open Set Metric Filter Topology AngularAxis

theorem local_short (s : BallFamily) (F : C(Ambient,ℂ)) (hs : ∀ y ∈ s.outer, F y ≠ 0) :
    ∃ T : ConvexCover s.inner, T.Short (.localMap s F hs) := by
  classical
  let q := AngularAxis.localMap s F hs
  have small (x : s.outer) : ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ ball x.val d, q.angle y ≠ q.angle x.val + halfTurn := by
    have hc : ContinuousAt q.angle x.val :=
      Placement.param.continuous.continuousAt.comp
        ((dir_cont (hs _ x.property)).comp F.continuous.continuousAt)
    have hn : q.angle x.val ≠ q.angle x.val + halfTurn := by
      intro he
      exact zero_ne_half (add_left_cancel ((add_zero _).trans he))
    obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (hc.eventually_ne hn)
    exact ⟨d,hd,fun _ h => hsub h⟩
  choose d hd hsmall using small
  have hc : s.outer ⊆ ⋃ x : s.outer, ball x.val (d x) :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hd _)⟩
  obtain ⟨b,hb⟩ := s.compact.elim_finite_subcover _ (fun _ => isOpen_ball) hc
  let B := balls s
  let T : ConvexCover s.inner := {
    J := B.J × ↥b
    U := fun i => B.U i.1 ∩ ball i.2.val.val (d i.2.val)
    isOpen := fun i => (B.isOpen _).inter isOpen_ball
    convex := fun i => (B.convex _).inter (convex_ball _ _)
    sub := fun i => inter_subset_left.trans (B.sub _)
    cover := fun y hy => by
      obtain ⟨i,hi⟩ := B.cover y hy
      obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp (hb (s.inside hy))
      exact ⟨(i,⟨j,hj⟩),hi,he⟩ }
  exact ⟨T,fun i => ⟨q.angle i.2.val.val + halfTurn,fun _ hy => hsmall _ _ hy.2⟩⟩

def normal : Fin 4 → ℂ →L[ℝ] ℝ :=
  ![Complex.reCLM,-Complex.reCLM,Complex.imCLM,-Complex.imCLM]

theorem vertical_cover {z : ℂ} (hz : z ≠ 0) : ∃ i, 0 < normal i z := by
  by_contra! h
  have a : z.re ≤ 0 := h 0
  have b : -z.re ≤ 0 := h 1
  have c : z.im ≤ 0 := h 2
  have d : -z.im ≤ 0 := h 3
  exact hz (Complex.ext (by rw [Complex.zero_re];linarith) (by rw [Complex.zero_im];linarith))

theorem missed (f : ℂ →L[ℝ] ℝ) : ∃ a : Circle, ∀ z, 0 < f z → direction z ≠ a := by
  have ex : ∃ a : Circle, f a.val ≤ 0 := by
    rcases le_total (f 1) 0 with h|h
    · exact ⟨1,h⟩
    · exact ⟨-1,by change f (-1) ≤ 0; rw [map_neg];linarith⟩
  obtain ⟨a,ha⟩ := ex
  refine ⟨a,fun z hz he => ?_⟩
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  rw [dir_eq hn] at he
  have heq : ‖z‖ • a.val = z := by
    rw [← he,Complex.real_smul]
    exact Standard.recover_phase z hn
  have h := congrArg f heq
  rw [map_smul,smul_eq_mul] at h
  exact (not_le.mpr hz) (h ▸ mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) ha)

def verticalTiles (ρ : Circle ≃ₜ Circle) : ConvexCover (vertical ρ).domain where
  J := Fin 4
  U i := {x | 0 < normal i x.1}
  isOpen i := isOpen_lt continuous_const ((normal i).continuous.comp continuous_fst)
  convex i := convex_halfSpace_gt
    ((normal i).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).isLinear _
  sub i x hx := by
    change x.1 ≠ 0
    change 0 < normal i x.1 at hx
    intro he
    rw [he,map_zero] at hx
    exact lt_irrefl _ hx
  cover x hx := vertical_cover hx

theorem axis (q : AngularAxis) : ∃ T : ConvexCover q.domain, T.Short q := by
  cases q with
  | localMap s F h => exact local_short s F h
  | vertical ρ =>
    refine ⟨verticalTiles ρ,fun i => ?_⟩
    obtain ⟨a,ha⟩ := missed (normal i)
    exact ⟨Placement.param (ρ a),fun y hy h =>
      ha y.1 hy (ρ.injective (Placement.param.injective h))⟩

end
end WildKnot.Energy.ConvexCover
