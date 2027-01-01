import Quadrisecants.EndCollarDiameter

/-!
# Height coordinates on the two cuts

The positive part of the height will follow the middle of the arc.
The two charts can be reversed independently, without changing their
images or centers.
-/

namespace Quadrisecants.EndCollar
open Set Metric Filter
open scoped Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {K U : Set Y} {x : Y}

structure CutHeight (K : Set Y) (x : Y) (U : Set Y) where
  H : C(Y,ℝ)
  left : CutBall K
  right : CutBall K
  leftSub : left.solid ⊆ U
  rightSub : right.solid ⊆ U
  apart : Disjoint left.solid right.solid
  positive : 0 < H x
  outside : ∀ z ∉ U, H z < 0
  zeros : K ∩ H ⁻¹' {0} = {left.center,right.center}
  leftAxis : ∀ q ∈ closedBall 0 left.r, H (left.e q) = q.2
  rightAxis : ∀ q ∈ closedBall 0 right.r, H (right.e q) = q.2

namespace CutBall

variable (B : CutBall K)

def height (y : Y) : ℝ := (B.e.symm y).2

theorem height_eq {q : ℂ × ℝ} (hq : q ∈ closedBall 0 B.r) : B.height (B.e q) = q.2 := by
  rw [height,B.e.left_inv (B.src hq)]

theorem height_center : B.height B.center = 0 :=
  B.height_eq (mem_closedBall_self B.pos.le)

theorem height_cont : ContinuousOn B.height B.solid := by
  apply B.e.continuousOn_symm.snd.mono
  rintro _ ⟨q,hq,rfl⟩
  exact B.e.map_source (B.src hq)

theorem from_axis {y : Y} (hy : y ∈ B.solid) (hk : y ∈ K) : B.e (0,B.height y) = y := by
  obtain ⟨⟨w,t⟩,hq,rfl⟩ := hy
  have eq : w = 0 := (B.straight _ hq).self_of_nhds.mp hk
  rw [B.height_eq hq,← eq]

theorem height_zero {y : Y} (hy : y ∈ B.solid) (hk : y ∈ K) :
    B.height y = 0 ↔ y = B.center := by
  constructor
  · intro eq
    exact (B.from_axis hy hk).symm.trans (by rw [eq]; rfl)
  · rintro rfl
    exact B.height_center

private def reflection : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) where
  toFun q := -q
  invFun q := -q
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

private theorem reflection_mem {q : ℂ × ℝ} {r : ℝ} (hq : q ∈ closedBall 0 r) :
    -q ∈ closedBall 0 r := by
  simpa only [mem_closedBall_zero_iff,norm_neg] using hq

def flip : CutBall K where
  e := reflection.toOpenPartialHomeomorph.trans B.e
  r := B.r
  pos := B.pos
  src _ hq := ⟨trivial,B.src (reflection_mem hq)⟩
  straight q hq := by
    filter_upwards [reflection.continuous.continuousAt.eventually
      (B.straight (-q) (reflection_mem hq))] with z hz
    exact hz.trans (neg_eq_zero)

theorem flip_center : B.flip.center = B.center := by
  change B.e (-0) = B.e 0
  rw [neg_zero]

theorem flip_solid : B.flip.solid = B.solid := by
  ext y
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨-q,reflection_mem hq,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨-q,reflection_mem hq,congrArg B.e (neg_neg q)⟩

theorem flip_height (y : Y) : B.flip.height y = -B.height y := rfl

end CutBall
end
end Quadrisecants.EndCollar
