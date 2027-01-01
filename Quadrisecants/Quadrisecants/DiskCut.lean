import Quadrisecants.Between
import Quadrisecants.SlitPolar

/-!
# The arc in the slit disk

The two obstacles may accumulate on the slit tip. Their closed lifts
carry the sign conditions on the finite edge and on the two rails.
-/
namespace Quadrisecants.Slit
open Set

variable {A B : Set ℂ} {ρ a b : ℝ}

theorem polar_chart (hp : 0 < ρ) : Zipper.Chart (polar ρ) 0 where
  cont := (continuous_polar ρ).continuousOn
  inj := injOn_polar hp
  avoids x _ := polar_ne_zero hp x
  tail ε hε := by
    obtain ⟨N,hN⟩ := polar_small ρ ε hε
    exact ⟨N,fun x _ => hN x⟩

theorem polar_front (hp : 0 < ρ) (t : ℝ) : ‖polar ρ (0,t)‖ = ρ := by
  simp [norm_polar hp]

structure Cut (ρ a b : ℝ) (A B : Set ℂ) where
  t : ℝ
  lt : a < t
  gt : t < b
  g : ℝ → ℂ
  cont : ContinuousOn g (Icc 0 1)
  inj : InjOn g (Icc 0 1)
  start : g 0 = polar ρ (0,t)
  stop : g 1 = 0
  avoids : ∀ r ∈ Ico (0 : ℝ) 1, g r ∉ A ∪ B
  slit : ∀ r ∈ Ico (0 : ℝ) 1, ¬ ((g r).im = 0 ∧ 0 ≤ (g r).re)
  inside : ∀ r ∈ Ioo (0 : ℝ) 1, ‖g r‖ < ρ

theorem cut (hp : 0 < ρ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hA : IsClosed A) (hB : IsClosed B) (hAB : A ∩ B ⊆ {0})
    (hs : ∀ s : ℝ, 0 ≤ s → polar ρ (s,0) ∉ A ∪ B ∧ polar ρ (s,1) ∉ A ∪ B)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, (polar ρ (0,t) ∈ A ↔ t = a) ∧
      (polar ρ (0,t) ∈ B ↔ t = b)) : Nonempty (Cut ρ a b A B) := by
  let L := liftSets A B 0 (polar ρ) hA hB hAB (continuous_polar ρ)
    (fun x _ => polar_ne_zero hp x) hs ha hab hb hf
  obtain ⟨t,ht,g,hg,hi,h₀,h₁,h⟩ := between (polar_chart hp) L ha hab hb
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans ht.1,ht.2.trans hb⟩
  refine ⟨⟨t,ht.1,ht.2,g,hg,hi,h₀,h₁,?_,?_,?_⟩⟩
  · rintro r ⟨hr,hr'⟩
    rcases hr.eq_or_lt with rfl|hr
    · rw [h₀]
      obtain ⟨hL,hR⟩ := hf t ⟨ht'.1.le,ht'.2.le⟩
      exact fun h' => h'.elim (fun e => ht.1.ne' (hL.mp e)) (fun e => ht.2.ne (hR.mp e))
    exact (h r ⟨hr,hr'⟩).1
  · rintro r ⟨hr,hr'⟩
    rcases hr.eq_or_lt with rfl|hr
    · rw [h₀]
      exact polar_avoids hp (x := (0,t)) ht'
    obtain ⟨x,hx,e⟩ := (h r ⟨hr,hr'⟩).2
    rw [← e]
    exact polar_avoids hp (x := x) hx.2
  · intro r hr
    obtain ⟨x,hx,e⟩ := (h r hr).2
    rw [← e,norm_polar hp]
    exact mul_lt_of_lt_one_right hp (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx.1))

end Quadrisecants.Slit
