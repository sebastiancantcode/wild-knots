import Quadrisecants.CannonLocal
import Quadrisecants.EndCollarContainment

/-! Translate the finite containment statement back from the origin. -/
namespace Quadrisecants.EndCollar
open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {L : Set E}

theorem uncenter {p : E} {r R : ℝ}
    (sub : ball (0:E) r \ ((fun x => x - p) '' L) ⊆ ball 0 R \ ((fun x => x - p) '' L))
    (h : Contained (ContinuousMap.inclusion sub)) : ∃ s : ball p r \ L ⊆ ball p R \ L, Contained (ContinuousMap.inclusion s) := by
  let M := (fun x => x - p) '' L
  let f : C(↥(ball p r \ L), ↥(ball (0:E) r \ M)) :=
    ⟨fun x => ⟨x.val - p, by
      refine ⟨?_, ?_⟩
      · simpa only [mem_ball, dist_zero_right, ← dist_eq_norm] using x.property.1
      · rintro ⟨y,hy,e⟩
        exact x.property.2 (sub_left_injective e ▸ hy)⟩,
      by apply Continuous.subtype_mk; fun_prop⟩
  let g : C(↥(ball (0:E) R \ M), ↥(ball p R \ L)) :=
    ⟨fun x => ⟨x.val + p, by
      refine ⟨?_,fun hx => x.property.2 ⟨_,hx,add_sub_cancel_right _ _⟩⟩
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, sub_zero, add_sub_cancel_right]
        using x.property.1⟩, by apply Continuous.subtype_mk; fun_prop⟩
  let j := g.comp ((ContinuousMap.inclusion sub).comp f)
  have eq (x : ↥(ball p r \ L)) : (j x).val = x.val := sub_add_cancel _ _
  have inc : ball p r \ L ⊆ ball p R \ L := fun x hx =>
    (show (j ⟨x,hx⟩).val = x from eq ⟨x,hx⟩) ▸ (j ⟨x,hx⟩).property
  have e : ContinuousMap.inclusion inc = j := by
    ext x
    exact (eq x).symm
  refine ⟨inc,?_⟩
  rw [e]
  exact (Contained.pre h f).post g

theorem FiniteAt.of_centered {p : E}
    (h : FiniteAt ((fun x => x - p) '' L) 0) : FiniteAt L p := by
  intro ε hε
  obtain ⟨r,hr,le,s,hs⟩ := h ε hε
  exact ⟨r,hr,le,uncenter s hs⟩

end
end Quadrisecants.EndCollar
