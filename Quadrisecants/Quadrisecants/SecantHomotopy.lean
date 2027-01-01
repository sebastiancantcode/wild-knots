import Quadrisecants.Window

namespace Quadrisecants.Family

open Set

/-- A secant column and its chart model deform to a common map while
preserving the zero set throughout both deformations. -/
theorem column_deform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Type*} [TopologicalSpace T] {K : Set E} {H : Chart E} {D : Set Base}
    (p q : View H K D) {i : T → Base} {z : T → ℝ}
    (ci : Continuous i) (cz : Continuous z) (hi : ∀ t, i t ∈ D)
    (horder : ∀ t, ‖q.point (i t)‖ < ‖p.point (i t)‖)
    (hz : ∀ t, z t < ‖q.point (i t)‖) (hl : ∀ t, -1 < z t) :
    ∃ F G : T × ℝ → E, Continuous F ∧ Continuous G ∧
      (∀ t, F (t,0) = Columns.point (p.point (i t)) (q.point (i t)) (z t)) ∧
      (∀ t, F (t,1) = G (t,1)) ∧
      (∀ t, G (t,0) = Secant.model H.ψ (diff p q (i t),z t)) ∧
      (∀ t, ∀ u ∈ Icc (0 : ℝ) 1,
        (F (t,u) = 0 ↔ z t = 0 ∧ diff p q (i t) = 0) ∧
        (G (t,u) = 0 ↔ z t = 0 ∧ diff p q (i t) = 0)) := by
  have cp := p.cp.comp_continuous ci hi
  have cq := q.cp.comp_continuous ci hi
  have cx := p.cx.comp_continuous ci hi
  have cy := q.cx.comp_continuous ci hi
  refine ⟨fun v => Secant.radialDeformation ‖p.point (i v.1)‖ ‖q.point (i v.1)‖
      (z v.1) v.2 (H.ψ (p.x (i v.1))) (H.ψ (q.x (i v.1))),
    fun v => Secant.chartDeformation H.ψ (p.x (i v.1)) (diff p q (i v.1)) (z v.1) v.2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Secant.radial_continuous (cp.norm.comp continuous_fst) (cq.norm.comp continuous_fst)
      (cz.comp continuous_fst) continuous_snd ((H.cont.comp cx).comp continuous_fst)
      ((H.cont.comp cy).comp continuous_fst) (fun v => horder v.1)
  · exact Secant.chart_continuous H.cont (cx.comp continuous_fst)
      ((cy.sub cx).comp continuous_fst) (cz.comp continuous_fst) continuous_snd
  · intro t
    simp only [Columns.point, Secant.radial_start, p.dir _ (hi t), q.dir _ (hi t),
      (Columns.direction_spec (p.pos _ (hi t))).2, (Columns.direction_spec (q.pos _ (hi t))).2]
  · intro t
    exact (Secant.chart_start H.ψ _ _ _ _ _).symm
  · intro t
    exact Secant.chart_end H.ψ _ _ _
  · intro t u hu
    refine ⟨?_, Secant.chart_zero_iff H.inj H.unit _ _ (hl t) u⟩
    rw [Secant.radial_zero_iff (H.unit _) (H.unit _) (horder t) (q.pos _ (hi t))
      (hz t) (hl t) hu, H.inj.eq_iff, diff, sub_eq_zero]

end Quadrisecants.Family
