import Quadrisecants.EndCollarBall

/-!
# Normal coordinates at the endpoints of the retained diameter

A signed dilation followed by translation puts the exterior of the
open chart ball on the nonnegative side at either pole.
-/

namespace Quadrisecants.EndCollar
open Set Metric Filter
open scoped Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {K L J : Set Y} {y : Y}

theorem CutBall.normal (B : CutBall K) (hy : y ∈ B.rim) (hk : y ∈ K) :
    NormalChart (B.holeᶜ \ K) y (Ici 0) := by
  obtain ⟨t,ht,rfl⟩ := B.pole hy hk
  have tn := abs_pos.mp (B.pos.trans_eq ht.symm)
  let g : (ℂ × ℝ) ≃ₜ (ℂ × ℝ) := (Homeomorph.smulOfNeZero t tn).trans
    (Homeomorph.addRight (0,t))
  have gz : g (0,0) = (0,t) := show t • (0 : ℂ × ℝ) + (0,t) = (0,t) by simp
  have mem : ((0,t) : ℂ × ℝ) ∈ closedBall 0 B.r := by
    simp [mem_closedBall,ht,B.pos.le]
  have src := B.src mem
  have tar : g (0,0) ∈ B.e.source := gz.symm ▸ src
  let f := g.toOpenPartialHomeomorph.trans B.e
  have hit : f (0,0) = B.e (0,t) := congrArg B.e gz
  refine ⟨f,⟨trivial,tar⟩,hit,?_⟩
  have near : Tendsto g (𝓝 (0,0)) (𝓝 (0,t)) := by rw [← gz]; exact g.continuous.continuousAt
  have left : ∀ᶠ q in 𝓝 ((0,t) : ℂ × ℝ), q.1 ∈ ball 0 B.r :=
    continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ B.pos)
  have pos : ∀ᶠ q in 𝓝 ((0,0) : ℂ × ℝ), 0 < q.2 + 1 :=
    (isOpen_lt continuous_const (continuous_snd.add continuous_const)).mem_nhds
      (show (0 : ℝ) < 0 + 1 by norm_num)
  filter_upwards [near.eventually (B.straight _ mem),near.eventually left,
    near.eventually (B.e.open_source.mem_nhds src),pos] with q code small dom hq
  have eq₁ : (g q).1 = t • q.1 := show t • q.1 + 0 = _ from add_zero _
  have eq₂ : (g q).2 = t * (q.2 + 1) := show t * q.2 + t = _ by rw [mul_add,mul_one]
  have out : B.e (g q) ∉ B.hole ↔ 0 ≤ q.2 := by
    rw [B.mem_hole dom,mem_ball,Prod.dist_eq,Prod.fst_zero,max_lt_iff,and_iff_right (mem_ball.mp small),
      eq₂,Real.dist_eq,Prod.snd_zero,sub_zero,abs_mul,ht,abs_of_pos hq,not_lt]
    calc
      B.r ≤ B.r * (q.2 + 1) ↔ B.r * 1 ≤ B.r * (q.2 + 1) := by rw [mul_one]
      _ ↔ _ := by rw [mul_le_mul_iff_right₀ B.pos,le_add_iff_nonneg_left]
  have off : B.e (g q) ∉ K ↔ q.1 ≠ 0 := by
    rw [code,eq₁,smul_eq_zero,or_iff_right tn]
  exact ⟨fun h => ⟨off.mp h.2,out.mp h.1⟩,fun h => ⟨out.mpr h.2,off.mpr h.1⟩⟩

theorem NormalChart.congr {T W : Set Y} {D : Set ℝ} (h : NormalChart T y D)
    (eq : T =ᶠ[𝓝 y] W) : NormalChart W y D := by
  obtain ⟨e,dom,rfl,rule⟩ := h
  refine ⟨e,dom,rfl,?_⟩
  filter_upwards [rule,(e.continuousAt dom).eventually eq] with q hq heq
  exact heq.symm.trans hq

theorem CutBall.normal_at (B : CutBall K) (hy : y ∈ B.rim) (hk : y ∈ K)
    (ext : B.holeᶜ =ᶠ[𝓝 y] L) (hl : J ⊆ L ∩ K) (dis : IsCompact ((L ∩ K) \ J))
    (mem : y ∈ J) : NormalChart (L \ J) y (Ici 0) := by
  apply (B.normal hy hk).congr
  have near : ((L ∩ K) \ J)ᶜ ∈ 𝓝 y := dis.isClosed.isOpen_compl.mem_nhds fun h => h.2 mem
  filter_upwards [ext,near] with z hz hs
  exact ⟨fun h => ⟨hz.mp h.1,fun hj => h.2 (hl hj).2⟩,
    fun h => ⟨hz.mpr h.1,fun hk' => hs ⟨⟨h.1,hk'⟩,h.2⟩⟩⟩

end
end Quadrisecants.EndCollar
