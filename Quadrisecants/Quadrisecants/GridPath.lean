import Quadrisecants.GridIncrement
import Quadrisecants.BandLift
import Quadrisecants.Window

/-! A regular edge has a stable increment up to its vertex correction. -/

namespace Quadrisecants.Grid
open Set Family Face Filter
open scoped Topology
noncomputable section

variable {a b u v : ℝ} {d : Base → ℂ} {P : ℝ → ℝ → ℂ}

theorem unit_edge {p : ℝ → ℂ} (hc : ContinuousOn p (Icc a b))
    (hn : ∀ t ∈ Icc a b, p t ≠ 0) :
    Edge (fun t => NormedSpace.normalize (p t)) a b :=
  ⟨(hc.norm.inv₀ fun t ht => norm_ne_zero_iff.mpr (hn t ht)).smul hc,
    fun t ht => NormedSpace.norm_normalize (hn t ht)⟩

def circulation (P : ℝ → ℝ → ℂ) (a b u v : ℝ) : ℤ :=
  (inc (P b) u v - inc (P a) u v) -
    (inc (fun x => P x v) a b - inc (fun x => P x u) a b)

theorem circulation_eq (ab : a ≤ b) (uv : u ≤ v)
    (hb : Edge (fun x => P x u) a b) (ht : Edge (fun x => P x v) a b)
    (hl : Edge (P a) u v) (hr : Edge (P b) u v) :
    (circulation P a b u v : ℝ) * (2 * Real.pi) = turn P a b u v := by
  simp only [circulation, Int.cast_sub, sub_mul, inc_eq ab hb, inc_eq ab ht,
    inc_eq uv hl, inc_eq uv hr, turn]
  ring

theorem circulation_zero (ab : a ≤ b) (uv : u ≤ v)
    (hc : ContinuousOn d (Icc a b ×ˢ Icc u v))
    (hn : ∀ x ∈ Icc a b ×ˢ Icc u v, d x ≠ 0) :
    circulation (phaseOf d) a b u v = 0 := by
  have h (t) (ht : t ∈ Icc u v) : Edge (fun x => phaseOf d x t) a b :=
    unit_edge (p := fun x => d (x,t))
      (hc.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,ht⟩))
      (fun x hx => hn _ ⟨hx,ht⟩)
  have k (x) (hx : x ∈ Icc a b) : Edge (phaseOf d x) u v :=
    unit_edge (p := fun t => d (x,t))
      (hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hx,ht⟩))
      (fun t ht => hn _ ⟨hx,ht⟩)
  have eq := circulation_eq (P := phaseOf d) ab uv (h _ (left_mem_Icc.mpr uv))
    (h _ (right_mem_Icc.mpr uv)) (k _ (left_mem_Icc.mpr ab)) (k _ (right_mem_Icc.mpr ab))
  have zero : turn (phaseOf d) a b u v = 0 :=
    bandTurn_zero (P := phaseOf d) (g := fun _ => u) (h := fun _ => v)
      ab continuous_const continuous_const (fun _ _ => uv)
      ((hc.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr (hn x hx)).smul hc)
      (fun x hx => NormedSpace.norm_normalize (hn x hx))
  exact Int.cast_eq_zero.mp ((mul_eq_zero.mp (eq.trans zero)).resolve_right Real.two_pi_pos.ne')

variable {Y : Type*} [TopologicalSpace Y]

set_option maxHeartbeats 300000 in
theorem inc_near {p : Y → ℝ → ℂ} (y : Y) (ab : a ≤ b)
    (hc : ContinuousOn (Function.uncurry p) (univ ×ˢ Icc a b))
    (hn : ∀ t ∈ Icc a b, p y t ≠ 0) :
    let q := fun z t => NormedSpace.normalize (p z t)
    ∀ᶠ z in 𝓝 y, inc (q z) a b = inc (q y) a b +
      (adj (q y b) (q z b) - adj (q y a) (q z a)) := by
  intro q
  let f : Y × Icc a b → ℂ := fun x => p x.1 x.2
  have cf : Continuous f := hc.comp_continuous
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    (fun x => ⟨mem_univ _,x.2.property⟩)
  let O := {x : Y × Icc a b | f x ≠ 0 ∧ dist (q x.1 x.2) (q y x.2) < 1}
  have sub : {y} ×ˢ (univ : Set (Icc a b)) ⊆ interior O := by
    rintro ⟨z,t⟩ ⟨(rfl : z = y),_⟩
    apply mem_interior_iff_mem_nhds.mpr
    have ne : f (z,t) ≠ 0 := hn t t.property
    have cq : ContinuousAt (fun x : Y × Icc a b => q x.1 x.2) (z,t) :=
      (cf.continuousAt.norm.inv₀ (norm_ne_zero_iff.mpr ne)).smul cf.continuousAt
    have hg : ContinuousAt (fun x : Y × Icc a b => (z,x.2)) (z,t) :=
      (continuous_const.prodMk continuous_snd).continuousAt
    have cp := cq.comp_of_eq hg rfl
    have he := (cf.continuousAt (x := (z,t))).eventually_ne ne
    have hlt : dist (q z t) (q z t) < 1 := by simp
    exact he.and ((cq.dist cp).eventually (gt_mem_nhds hlt))
  obtain ⟨U,V,hu,_,hy,hv,h⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior sub
  have c (z : Y) : ContinuousOn (p z) (Icc a b) :=
    hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨mem_univ _,ht⟩)
  filter_upwards [hu.mem_nhds (hy (mem_singleton y))] with z hz
  have g (t) (ht : t ∈ Icc a b) : (z, (⟨t,ht⟩ : Icc a b)) ∈ O :=
    interior_subset (h ⟨hz,hv (mem_univ _)⟩)
  exact inc_perturb ab (unit_edge (c y) hn) (unit_edge (c z) (fun t ht => (g t ht).1))
    (fun t ht => (g t ht).2)

end
end Quadrisecants.Grid
