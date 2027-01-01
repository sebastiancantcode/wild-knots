import Quadrisecants.FiniteBase
import Quadrisecants.ArcAvoid

/-!
# Finite containment passes to subarcs, including at their endpoints

Perturb the loop inside the complement of the smaller arc. The
perturbation can avoid the entire arc. This only needs to be proved at
one basepoint of a ball with the smaller arc deleted.
-/
namespace Quadrisecants.EndCollar
open Set Metric Family
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E} {a b c d : ℝ} {p : E}

theorem FiniteAt.subarc (hd : Module.finrank ℝ E = 3)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) (s : Icc c d ⊆ Icc a b)
    (h : FiniteAt (f '' Icc a b) p) : FiniteAt (f '' Icc c d) p := by
  intro ε he
  obtain ⟨r,hr,le,inc,ctrl⟩ := h ε he
  let K := f '' Icc a b
  let J := f '' Icc c d
  have jk : J ⊆ K := image_mono s
  let V := ball p r \ J
  have op : IsOpen V := isOpen_ball.sdiff (isCompact_Icc.image_of_continuousOn (hf.mono s)).isClosed
  have pc : IsPathConnected V :=
    path_connected_sdiff hd isCompact_Icc (hf.mono s) (hi.mono s) isOpen_ball
      (convex_ball _ _).isPreconnected ⟨p,mem_ball_self hr⟩
  let _ := isPathConnected_iff_pathConnectedSpace.mp pc
  have hV : (V \ K).Nonempty := (path_connected_sdiff hd isCompact_Icc hf hi op
    pc.isConnected.isPreconnected pc.nonempty).nonempty
  obtain ⟨x,hx⟩ := hV
  let g := ContinuousMap.inclusion (show V \ K ⊆ V from sdiff_subset)
  refine ⟨r,hr,le,sdiff_subset_sdiff_left (ball_subset_ball le),?_⟩
  apply Contained.of_onto g ⟨x,hx⟩ (surjective_sdiff hd isCompact_Icc hf hi rfl op _)
  have left : V \ K ⊆ ball p r \ K := fun _ h => ⟨h.1.1,h.2⟩
  have right : ball p ε \ K ⊆ ball p ε \ J := sdiff_subset_sdiff_right jk
  exact ctrl.mono left right

end
end Quadrisecants.EndCollar
