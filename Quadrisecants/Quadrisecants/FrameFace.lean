import Quadrisecants.FramePhase
import Quadrisecants.Winding
import Quadrisecants.BandLift

/-! A signed integer on a face from a section along its four edges.
The frame on the interior can be chosen independently on each face. -/

namespace Quadrisecants.Spin
open Set Face
noncomputable section

structure Tile where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a ≤ b
  cd : c ≤ d

namespace Tile
variable (R : Tile)

def carrier : Set (ℝ × ℝ) := Icc R.a R.b ×ˢ Icc R.c R.d

def rim : Set (ℝ × ℝ) := {p ∈ R.carrier |
  p.1 = R.a ∨ p.1 = R.b ∨ p.2 = R.c ∨ p.2 = R.d}

def phaseOf (w z : ℝ × ℝ → Vec) (s t : ℝ) := phase (w (s,t)) (z (s,t))

def defect (w z : ℝ × ℝ → Vec) := turn (phaseOf w z) R.a R.b R.c R.d

variable {R} {v : ℝ × ℝ → Point} {w z u : ℝ × ℝ → Vec}

theorem restrict (h : FieldOn v w R.carrier) : FieldOn v w R.rim :=
  ⟨h.cont.mono (fun _ e => e.1),fun _ e => h.off _ e.1,fun _ e => h.frame _ e.1⟩

theorem row (h : FieldOn v w R.rim) {t : ℝ} (e : t = R.c ∨ t = R.d) :
    FieldOn (fun x => v (x,t)) (fun x => w (x,t)) (Icc R.a R.b) := by
  have ht : t ∈ Icc R.c R.d := e.elim
    (fun l => l.symm ▸ left_mem_Icc.mpr R.cd) (fun l => l.symm ▸ right_mem_Icc.mpr R.cd)
  exact h.comp (continuous_id.prodMk continuous_const)
    (fun _ hx => ⟨⟨hx,ht⟩,Or.inr (Or.inr e)⟩)

theorem col (h : FieldOn v w R.rim) {s : ℝ} (e : s = R.a ∨ s = R.b) :
    FieldOn (fun x => v (s,x)) (fun x => w (s,x)) (Icc R.c R.d) := by
  have hs : s ∈ Icc R.a R.b := e.elim
    (fun l => l.symm ▸ left_mem_Icc.mpr R.ab) (fun l => l.symm ▸ right_mem_Icc.mpr R.ab)
  exact h.comp (continuous_const.prodMk continuous_id)
    (fun _ hx => ⟨⟨hs,hx⟩,e.imp_right (fun g => Or.inl g)⟩)

theorem integral (hw : FieldOn v w R.rim) (hz : FieldOn v z R.rim) :
    ∃! n : ℤ, R.defect w z = n * (2 * Real.pi) := by
  obtain ⟨n,hn⟩ := (integral_turn (P := phaseOf w z) R.ab R.cd
    ((row hw (.inl rfl)).change (row hz (.inl rfl)))
    ((row hw (.inr rfl)).change (row hz (.inr rfl)))
    ((col hw (.inl rfl)).change (col hz (.inl rfl)))
    ((col hw (.inr rfl)).change (col hz (.inr rfl)))).1
  exact ⟨n,hn,fun m hm => Int.cast_injective (α := ℝ)
    (mul_right_cancel₀ Real.two_pi_pos.ne' (hm.symm.trans hn))⟩

theorem compose (hw : FieldOn v w R.rim) (hz : FieldOn v z R.rim)
    (hu : FieldOn v u R.rim) :
    R.defect w z + R.defect z u = R.defect w u := by
  have b := increment_comp (row hw (.inl rfl)) (row hz (.inl rfl)) (row hu (.inl rfl)) R.ab
  have t := increment_comp (row hw (.inr rfl)) (row hz (.inr rfl)) (row hu (.inr rfl)) R.ab
  have l := increment_comp (col hw (.inl rfl)) (col hz (.inl rfl)) (col hu (.inl rfl)) R.cd
  have r := increment_comp (col hw (.inr rfl)) (col hz (.inr rfl)) (col hu (.inr rfl)) R.cd
  unfold increment at b t l r
  unfold defect turn phaseOf
  linarith only [b,t,l,r]

theorem extends_zero (hw : FieldOn v w R.carrier) (hz : FieldOn v z R.carrier) :
    R.defect w z = 0 := by
  have h := hw.change hz
  exact bandTurn_zero (P := phaseOf w z) (g := fun _ => R.c) (h := fun _ => R.d)
    R.ab continuous_const continuous_const (fun _ _ => R.cd) h.1 h.2

/-- Changing the frame on the whole face preserves the defect computed
against the fixed frame on its perimeter. -/
theorem independent (hw : FieldOn v w R.carrier) (hz : FieldOn v z R.carrier)
    (hu : FieldOn v u R.rim) :
    R.defect w u = R.defect z u := by
  rw [← compose (restrict hw) (restrict hz) hu,extends_zero hw hz,zero_add]

end Tile
end
end Quadrisecants.Spin
