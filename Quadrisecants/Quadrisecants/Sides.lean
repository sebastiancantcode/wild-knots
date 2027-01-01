import Quadrisecants.Terminal
import Quadrisecants.HalfBall
import Quadrisecants.ExtendedSlit

/-!
# From path separation to opposite signs in a chart
-/
namespace Quadrisecants.Slit

open Set

variable {ρ : ℝ} {γ η : ℝ → ℂ}

theorem Pair.opposite (D : Pair ρ γ η) (hs : Straightening) (hp : 0 < ρ)
    (hr : ρ ≤ 1) (hg : Approach ρ γ) (he : Approach ρ η) :
    ∃ H : ℂ ≃ₜ ℂ, (∀ t ∈ Icc (0 : ℝ) 1, H (t : ℂ) = (t : ℂ)) ∧
      ∃ x ∈ Ico (0 : ℝ) 1, ∃ y ∈ Ico (0 : ℝ) 1,
      ∀ s ∈ Ico x 1, ∀ t ∈ Ico y 1, (H (γ s)).im * (H (η t)).im < 0 := by
  obtain ⟨H,h0,hf,hm⟩ := D.arc.chart hs hr
  obtain ⟨ε,hε,hsg⟩ := half_ball (S := D.free) hp H h0
    (fun z hz => (and_iff_right hz).trans (hm z hz))
  obtain ⟨x,hx,hx₀,hx'⟩ := small_tail D.hr.2 hε
    (H.continuous.comp_continuousOn hg.cont) (by simp [hg.stop,h0])
  obtain ⟨y,hy,hy₀,hy'⟩ := small_tail D.hs.2 hε
    (H.continuous.comp_continuousOn he.cont) (by simp [he.stop,h0])
  refine ⟨H,hf,x,⟨hx₀,hx.2⟩,y,⟨hy₀,hy.2⟩,?_⟩
  intro s h t k
  have h' : s ∈ Ico D.r 1 := ⟨hx.1.trans h.1,h.2⟩
  have k' : t ∈ Ico D.s 1 := ⟨hy.1.trans k.1,k.2⟩
  exact hsg _ (D.left_free h') _ (D.right_free k') (hx' s h) (hy' t k)
    (D.separate hp hg he h' k')

def baseSegment := Complex.ofReal '' Icc (0 : ℝ) 1

private theorem off {z : ℂ} (h : z ∉ baseSegment) (hz : ‖z‖ ≤ 1) : z ∉ ray := by
  rintro ⟨hi,hr⟩
  exact h ⟨z.re,⟨hr,(Complex.re_le_norm _).trans hz⟩,Complex.ext rfl hi.symm⟩

private theorem initial (hg : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ baseSegment) :
    0 < ‖γ 0‖ := by
  apply norm_pos_iff.mpr
  intro e
  exact hg 0 (left_mem_Ico.mpr zero_lt_one) ⟨0,left_mem_Icc.mpr zero_le_one,by simp [e]⟩

theorem sides (hs : Straightening) (cg : ContinuousOn γ (Icc 0 1))
    (ce : ContinuousOn η (Icc 0 1)) (eg : γ 1 = 0) (ee : η 1 = 0)
    (ng : ∀ t ∈ Ico (0 : ℝ) 1, γ t ∉ baseSegment)
    (ne : ∀ t ∈ Ico (0 : ℝ) 1, η t ∉ baseSegment)
    (hd : Disjoint (γ '' Ico 0 1) (η '' Ico 0 1)) :
    ∃ (H : ℂ ≃ₜ ℂ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ z ∈ baseSegment, H z = z) ∧
      ∃ x ∈ Ico (0 : ℝ) 1, ∃ y ∈ Ico (0 : ℝ) 1,
      (∀ s ∈ Ico x 1, 0 < σ * (H (γ s)).im) ∧ ∀ t ∈ Ico y 1, σ * (H (η t)).im < 0 := by
  obtain ⟨ρ,hp,hr⟩ := exists_between
    (lt_min (lt_min (initial ng) (initial ne)) zero_lt_one)
  rw [lt_min_iff,lt_min_iff] at hr
  have ag : Approach ρ γ :=
    ⟨cg,eg,hr.1.1,fun t h ht => off (ng t h) (ht.trans hr.2.le)⟩
  have ae : Approach ρ η :=
    ⟨ce,ee,hr.1.2,fun t h ht => off (ne t h) (ht.trans hr.2.le)⟩
  rcases pair hp ag ae hd with hD | hD
  · obtain ⟨H,hf,x,hx,y,hy,h⟩ := (Classical.choice hD).opposite hs hp hr.2.le ag ae
    obtain ⟨σ,hσ,hu,hd⟩ := orient (f := fun s => (H (γ s)).im)
      (g := fun t => (H (η t)).im) hx.2 hy.2 h
    refine ⟨H,σ,hσ,?_,x,hx,y,hy,hu,hd⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hf t ht
  · obtain ⟨H,hf,y,hy,x,hx,h⟩ := (Classical.choice hD).opposite hs hp hr.2.le ae ag
    obtain ⟨σ,hσ,hu,hd⟩ := orient (f := fun s => (H (γ s)).im)
      (g := fun t => (H (η t)).im) hx.2 hy.2
      (fun s hs' t ht => by rw [mul_comm]; exact h t ht s hs')
    refine ⟨H,σ,hσ,?_,x,hx,y,hy,hu,hd⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hf t ht

end Quadrisecants.Slit
