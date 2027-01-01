import Quadrisecants.MovingChart
import Quadrisecants.MovingColumn
import Quadrisecants.Solid

/-! The moving angular difference uses the original, unscaled secant
columns. On one ball of viewpoints its zero sets are exactly the bases
of the fibers, with a jointly continuous height on the whole product. -/

namespace Quadrisecants.Family.Patch

open Set Metric Columns
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K} (P : Patch w L U)

def d (_ : Patch w L U) (y : E) (i : Base) : ℂ :=
  w.H.read (w.q.point i - y) - w.H.read (w.p.point i - y)

def level (_ : Patch w L U) (y : E) (i : Base) : ℝ :=
  movingHeight (w.p.point i) (w.q.point i) y

theorem d_zero : EqOn (P.d 0) (diff w.p w.q) P.R.base := by
  intro i hi
  rw [d, sub_zero, sub_zero, w.p.read_point (P.sub hi), w.q.read_point (P.sub hi)]
  rfl

theorem level_zero {i : Base} (hi : i ∈ P.R.base) : P.level 0 i = 0 :=
  movingHeight_zero (P.order i hi).2

structure Moving (P : Patch w L U) (ε : ℝ) : Prop where
  size : ε ∈ Ioo 0 P.η
  cont_d : ContinuousOn (Function.uncurry P.d) (ball 0 ε ×ˢ P.R.base)
  initial : EqOn (P.d 0) (diff w.p w.q) P.R.base
  inside : ∀ y ∈ ball 0 ε, ∀ i ∈ P.R.base, P.d y i = 0 → i ∈ interior P.R.base
  cont_level : ContinuousOn (Function.uncurry P.level) (ball 0 ε ×ˢ P.R.base)
  bound : ∀ y ∈ ball 0 ε, ∀ i ∈ P.R.base, |P.level y i| < P.η
  hit : ∀ y ∈ ball 0 ε, ∀ i ∈ P.R.base, ∀ z ∈ Icc (-P.η) P.η,
    P.mapPoint (i,z) = y ↔ P.d y i = 0 ∧ z = P.level y i

private theorem control :
    ∃ ε ∈ Ioo 0 P.η, ∀ y ∈ ball (0 : E) ε,
      y ∉ P.mapPoint '' frontier P.solid ∧
      ∀ i ∈ P.R.base, w.p.point i - y ∈ w.H.zone ∧ w.q.point i - y ∈ w.H.zone ∧
        ‖w.q.point i - y‖ < ‖w.p.point i - y‖ ∧ |P.level y i| < P.η := by
  let _ : CompactSpace P.R.base := isCompact_iff_compactSpace.mp P.R.compact
  have cp : Continuous (fun i : P.R.base => w.p.point i) :=
    w.p.cp.comp_continuous continuous_subtype_val (fun i => P.sub i.property)
  have cq : Continuous (fun i : P.R.base => w.q.point i) :=
    w.q.cp.comp_continuous continuous_subtype_val (fun i => P.sub i.property)
  obtain ⟨δ, hδ, radial⟩ := movingHeight_uniform cp cq
    (fun i => (P.order i i.property).2) P.height.1
  obtain ⟨V, hV, h0, vp⟩ := w.H.stable P.R.compact (w.p.cp.mono P.sub)
    (fun _ hi => w.p.to_zone (P.sub hi))
  obtain ⟨W, hW, h1, vq⟩ := w.H.stable P.R.compact (w.q.cp.mono P.sub)
    (fun _ hi => w.q.to_zone (P.sub hi))
  have hclosed := (P.compact_edge.image_of_continuousOn
    (P.cont.mono P.compact.isClosed.frontier_subset)).isClosed
  have h2 : 0 ∈ (P.mapPoint '' frontier P.solid)ᶜ := by
    rintro ⟨x,hx,e⟩
    exact P.edge_ne hx e
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp
    ((hV.inter (hW.inter hclosed.isOpen_compl)).mem_nhds ⟨h0,h1,h2⟩)
  refine ⟨min r δ, ⟨lt_min hr hδ.1, (min_le_right _ _).trans_lt hδ.2⟩, ?_⟩
  intro y hy
  have hm := sub (ball_subset_ball (min_le_left r δ) hy)
  have hn : ‖y‖ < δ := (mem_ball_zero_iff.mp hy).trans_le (min_le_right _ _)
  exact ⟨hm.2.2, fun i hi => ⟨vp i hi y hm.1, vq i hi y hm.2.1, radial y hn ⟨i,hi⟩⟩⟩

/-- All the identities and bounds hold on a single open ball. -/
theorem moving : ∃ ε, P.Moving ε := by
  obtain ⟨ε, hε, ctrl⟩ := P.control
  let S := ball (0 : E) ε ×ˢ P.R.base
  have cp : ContinuousOn (fun v : E × Base => w.p.point v.2) S :=
    w.p.cp.comp continuous_snd.continuousOn (fun _ hv => P.sub hv.2)
  have cq : ContinuousOn (fun v : E × Base => w.q.point v.2) S :=
    w.q.cp.comp continuous_snd.continuousOn (fun _ hv => P.sub hv.2)
  have cy : ContinuousOn (fun v : E × Base => v.1) S := continuous_fst.continuousOn
  have bound (y) (hy : y ∈ ball (0 : E) ε) (i) (hi : i ∈ P.R.base) :
      |P.level y i| < P.η := ((ctrl y hy).2 i hi).2.2.2
  have hit (y) (hy : y ∈ ball (0 : E) ε) (i) (hi : i ∈ P.R.base)
      (z) (hz : z ∈ Icc (-P.η) P.η) :
      P.mapPoint (i,z) = y ↔ P.d y i = 0 ∧ z = P.level y i := by
    obtain ⟨hp, hq, ord, _⟩ := (ctrl y hy).2 i hi
    have ho := P.order i hi
    change point (w.p.point i) (w.q.point i) z = y ↔ _
    rw [point_eq_iff_movingHeight ho.2 hq.1 ord (hz.2.trans_lt ho.1), d, sub_eq_zero,
      ← w.H.inj.eq_iff, w.H.ψ_read_direction hp, w.H.ψ_read_direction hq, and_comm, eq_comm
        (a := direction (w.q.point i - y))]
    rfl
  refine ⟨ε, hε, ?_, P.d_zero, ?_, ?_, bound, hit⟩
  · exact (w.H.continuousOn_read.comp (cq.sub cy)
      (fun v hv => ((ctrl v.1 hv.1).2 v.2 hv.2).2.1)).sub
      (w.H.continuousOn_read.comp (cp.sub cy)
        (fun v hv => ((ctrl v.1 hv.1).2 v.2 hv.2).1))
  · intro y hy i hi he
    have hz : P.level y i ∈ Icc (-P.η) P.η := abs_le.mp (bound y hy i hi).le
    have hm : (i, P.level y i) ∈ P.solid := ⟨hi, hz⟩
    by_contra nh
    apply (ctrl y hy).1
    refine ⟨(i, P.level y i), ⟨subset_closure hm, ?_⟩, (hit y hy i hi _ hz).mpr ⟨he,rfl⟩⟩
    rw [P.interior_solid]
    exact fun e => nh e.1
  · exact cq.norm.sub ((cq.sub cy).norm.mul ((cp.norm.sub cq.norm).div
      ((cp.sub cy).norm.sub (cq.sub cy).norm) (fun v hv =>
        (sub_pos.mpr ((ctrl v.1 hv.1).2 v.2 hv.2).2.2.1).ne')))

variable {P} {ε : ℝ}

theorem Moving.level_le_norm (m : P.Moving ε) {y : E} (hy : y ∈ ball 0 ε)
    {i : Base} (hi : i ∈ P.R.base) (hd : P.d y i = 0) : |P.level y i| ≤ ‖y‖ := by
  have ho := P.order i hi
  have hz : P.level y i ∈ Icc (-P.η) P.η := abs_le.mp (m.bound y hy i hi).le
  have he : point (w.p.point i) (w.q.point i) (P.level y i) = y :=
    (m.hit y hy i hi _ hz).mpr ⟨hd,rfl⟩
  exact (height_le_norm ho.2 (hz.2.trans_lt ho.1)).trans_eq (congrArg norm he)

theorem Moving.graph (m : P.Moving ε) {y : E} (hy : y ∈ ball 0 ε) :
    P.solid ∩ P.mapPoint ⁻¹' {y} =
      (fun i => (i, P.level y i)) '' {i ∈ P.R.base | P.d y i = 0} := by
  ext ⟨i,z⟩
  constructor
  · rintro ⟨⟨hi,hz⟩, he⟩
    obtain ⟨hd,rfl⟩ := (m.hit y hy i hi z hz).mp he
    exact ⟨i,⟨hi,hd⟩,rfl⟩
  · rintro ⟨j,⟨hj,hd⟩,e⟩
    rw [← e]
    have hz := abs_le.mp (m.bound y hy j hj).le
    exact ⟨⟨hj,hz⟩,(m.hit y hy j hj _ hz).mpr ⟨hd,rfl⟩⟩

end
end Quadrisecants.Family.Patch
