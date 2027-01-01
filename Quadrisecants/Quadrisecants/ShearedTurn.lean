import Quadrisecants.ArgumentChange
import Quadrisecants.BandLift

/-! Invariance of the boundary turn under translation of the vertical fibers. -/

namespace Quadrisecants.Face

open Set

theorem Edge.change_translate {p : ℝ → ℂ} {s t : ℝ} (c : ℝ) (st : s ≤ t)
    (hp : Edge p (c + s) (c + t)) :
    changeArg p (c + s) (c + t) = changeArg (fun y => p (c + y)) s t := by
  obtain ⟨f, hf⟩ := hp.lift
  have hm : MapsTo (fun y => c + y) (Icc s t) (Icc (c + s) (c + t)) :=
    fun _ hy => ⟨add_le_add le_rfl hy.1, add_le_add le_rfl hy.2⟩
  have he : Lifts (fun y => p (c + y)) s t (fun y => f (c + y)) :=
    ⟨hf.1.comp (continuous_const.add continuous_id).continuousOn hm,
      fun y hy => hf.2 _ (hm hy)⟩
  rw [hf.change (add_le_add le_rfl st), he.change st]

/-- Horizontal changes are already identical. Only the vertical edge
parameters need translation, by the two endpoint values of g. -/
theorem bandTurn_translate {P : ℝ → ℝ → ℂ} {a b s t : ℝ} (g : ℝ → ℝ)
    (st : s ≤ t) (ha : Edge (P a) (g a + s) (g a + t))
    (hb : Edge (P b) (g b + s) (g b + t)) :
    bandTurn P a b (fun x => g x + s) (fun x => g x + t) =
      turn (fun x y => P x (g x + y)) a b s t := by
  simp only [bandTurn, turn, ha.change_translate (g a) st, hb.change_translate (g b) st]

end Quadrisecants.Face
