import Quadrisecants.AbelianImage
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The uniform condition on small sets in a compact arc complement

A loop in S which vanishes in the abelianization of π₁(S) is null in
a single small ambient set T. This conclusion holds at every base point.
-/

namespace Quadrisecants.Wild
open Set Metric Trace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {L : Set E}

def LocalAbelian (L : Set E) (p : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∃ h : ball p r \ L ⊆ ball p ε \ L, AbelianIn h

def UniformAbelian (L : Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ S : Set E, S ⊆ Lᶜ → (∀ x ∈ S, ∀ y ∈ S, dist x y < δ) →
      ∃ T : Set E, T ⊆ Lᶜ ∧ (∀ x ∈ T, ∀ y ∈ T, dist x y < ε) ∧
        ∃ s : S ⊆ T, AbelianIn s

theorem uncenter {p : E} {r R : ℝ}
    (sub : ball (0:E) r \ ((fun x => x - p) '' L) ⊆ ball 0 R \ ((fun x => x - p) '' L))
    (h : AbelianIn sub) : ∃ s : ball p r \ L ⊆ ball p R \ L, AbelianIn s := by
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
  unfold AbelianIn
  rw [e]
  exact (AbelianImage.pre h f).post g

theorem local_of_centered {p : E}
    (h : LocalAbelian ((fun x => x - p) '' L) 0) : LocalAbelian L p := by
  intro ε hε
  obtain ⟨r,hr,s,hs⟩ := h ε hε
  exact ⟨r,hr,uncenter s hs⟩

end
end Quadrisecants.Wild
