import Quadrisecants.Tip
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# A spherical chart from a straightened planar arc

The horizontal coordinate is doubled to keep the whole segment from 0 to 1
in the interior of the square. A choice of sign orders the two sides.
-/

noncomputable section
namespace Quadrisecants.Slit

open Set Metric Filter Realize
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]
variable (e : OpenPartialHomeomorph (sphere (0 : E) 1) ℂ) (H : ℂ ≃ₜ ℂ) (σ : ℝ)

def chartSquare (x y : Coord) : E :=
  ↑(e.symm (H.symm ⟨2 * (x : ℝ), σ * (y : ℝ)⟩))

private theorem decode (ht : e.target = univ) {z : sphere (0 : E) 1}
    {x y : Coord} (heq : (z : E) = chartSquare e H σ x y) :
    H (e z) = ⟨2 * (x : ℝ), σ * (y : ℝ)⟩ := by
  have hz : z = e.symm (H.symm ⟨2 * (x : ℝ), σ * (y : ℝ)⟩) := Subtype.ext heq
  rw [hz, e.right_inv (by rw [ht]; exact mem_univ _), H.apply_symm_apply]

private theorem twice_sign (hσ : σ = 1 ∨ σ = -1) (u : ℝ) : σ * (σ * u) = u := by
  rcases hσ with rfl | rfl <;> simp

theorem chartSquare_chart (ht : e.target = univ) (hσ : σ = 1 ∨ σ = -1) :
    Cone.Chart (chartSquare e H σ) where
  unit x y := mem_sphere_zero_iff_norm.mp (e.symm (H.symm ⟨2 * (x : ℝ), σ * (y : ℝ)⟩)).2
  continuous := by
    have he : Continuous e.symm :=
      continuous_iff_continuousAt.mpr fun _ ↦ e.continuousAt_symm (by rw [ht]; exact mem_univ _)
    have hc : Continuous fun p : Coord × Coord ↦
        (⟨2 * (p.1 : ℝ), σ * (p.2 : ℝ)⟩ : ℂ) := by
      simp_rw [Complex.mk_eq_add_mul_I]
      fun_prop
    exact (he.comp (H.symm.continuous.comp hc)).subtype_val
  injective := by
    rintro ⟨x, y⟩ ⟨u, v⟩ heq
    let z := e.symm (H.symm ⟨2 * (x : ℝ), σ * (y : ℝ)⟩)
    have hx := decode e H σ ht (z := z) (x := x) (y := y) rfl
    have hu := decode e H σ ht (z := z) (x := u) (y := v) heq
    obtain ⟨h₁, h₂⟩ := Complex.mk.inj (hx.symm.trans hu)
    have hne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> simp
    exact Prod.ext (Subtype.ext (mul_left_cancel₀ two_ne_zero h₁))
      (Subtype.ext (mul_left_cancel₀ hne h₂))
  inside := by
    intro x y hx hy
    let z := e.symm (H.symm ⟨2 * (x : ℝ), σ * (y : ℝ)⟩)
    have hz : z ∈ e.source := e.map_target (by rw [ht]; exact mem_univ _)
    have hcoord := decode e H σ ht (z := z) (x := x) (y := y) rfl
    let U := {w : ℂ | |w.re / 2| < 1 ∧ |σ * w.im| < 1}
    have hU : IsOpen U :=
      (isOpen_lt (Complex.continuous_re.div_const 2).abs continuous_const).inter
        (isOpen_lt (continuous_const.mul Complex.continuous_im).abs continuous_const)
    have hu : H (e z) ∈ U := by
      rw [hcoord]
      change |2 * (x : ℝ) / 2| < 1 ∧ |σ * (σ * (y : ℝ))| < 1
      rw [mul_div_cancel_left₀ _ two_ne_zero, twice_sign σ hσ]
      exact ⟨hx, hy⟩
    have hc : ContinuousAt (H ∘ e) z := H.continuous.continuousAt.comp (e.continuousAt hz)
    apply (preimage_coe_mem_nhds_subtype (a := z)).mp
    filter_upwards [e.open_source.mem_nhds hz, hc.preimage_mem_nhds (hU.mem_nhds hu)]
      with v hv hvU
    have hv' : H (e v) ∈ U := hvU
    let i : Coord := ⟨(H (e v)).re / 2, abs_le.mp hv'.1.le⟩
    let j : Coord := ⟨σ * (H (e v)).im, abs_le.mp hv'.2.le⟩
    have he : (⟨2 * (i : ℝ), σ * (j : ℝ)⟩ : ℂ) = H (e v) := by
      apply Complex.ext
      · exact mul_div_cancel₀ _ two_ne_zero
      · exact twice_sign σ hσ _
    refine ⟨(i, j), ?_⟩
    change chartSquare e H σ i j = (v : E)
    rw [chartSquare, he, H.symm_apply_apply, e.left_inv hv]

theorem horizontal {h : ℝ → E} {k : ℝ → sphere (0 : E) 1} {a l u r b : ℝ}
    (ht : e.target = univ) (hσ : σ = 1 ∨ σ = -1) (ha : a < l) (hb : r < b)
    (hc : ContinuousOn h (Icc a b)) (heq : ∀ t ∈ Icc a b, (k t : E) = h t)
    (hsub : MapsTo k (Icc a b) e.source)
    (hline : ∀ t ∈ Icc l u, t ∈ Icc a b ∧ ∃ s ∈ Icc (0 : ℝ) 1, H (e (k t)) = (s : ℂ))
    (hup : ∀ t ∈ Ico a l, t ∈ Icc a b ∧ 0 < σ * (H (e (k t))).im)
    (hdown : ∀ t ∈ Ioc r b, t ∈ Icc a b ∧ σ * (H (e (k t))).im < 0) :
    Nonempty (Tip.Horizontal h l u r) := by
  have height {t : ℝ} (ht' : t ∈ Icc a b) {x y : Coord} (he : h t = chartSquare e H σ x y) :
      σ * (H (e (k t))).im = (y : ℝ) := by
    rw [decode e H σ ht ((heq t ht').trans he)]
    exact twice_sign σ hσ _
  refine ⟨⟨chartSquare e H σ, chartSquare_chart e H σ ht hσ, a, b, ha, hb, hc, ?_, ?_, ?_⟩⟩
  · intro t ht'
    obtain ⟨htb, s, hs, he⟩ := hline t ht'
    have hs' : |s / 2| < 1 := abs_lt.mpr (by constructor <;> linarith [hs.1, hs.2])
    let x : Coord := ⟨s / 2, abs_le.mp hs'.le⟩
    have hz : (⟨2 * (x : ℝ), σ * (Sided.zero : ℝ)⟩ : ℂ) = (s : ℂ) := by
      apply Complex.ext
      · exact mul_div_cancel₀ _ two_ne_zero
      · exact mul_zero _
    refine ⟨x, hs', ?_⟩
    rw [chartSquare, hz, ← he, H.symm_apply_apply, e.left_inv (hsub htb), heq t htb]
  · intro t ht' x y he
    exact (height (hup t ht').1 he) ▸ (hup t ht').2
  · intro t ht' x y he
    exact (height (hdown t ht').1 he) ▸ (hdown t ht').2

end Quadrisecants.Slit
