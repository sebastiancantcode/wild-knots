import Quadrisecants.ArcTransfer
import Quadrisecants.ArcTails

/-!
# Centering the viewing arc

The arc used to construct a direction window can extend past both ends
of the deleted arc. Reparametrize the entire viewing arc so as to keep
both distant ends, even when the viewing point is very near one of them.
-/

namespace Quadrisecants.Family.ParamArc
open Set Wild Local Face Angular Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {K : Set E}

def centered {f : ℝ → E} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b)) :
    ParamArc ((fun x => x - f t) '' (f '' Icc a b)) where
  a := a
  b := b
  p := t
  base := ht
  k := fun u => f u - f t
  cont := hc.sub continuousOn_const
  inj := fun _ hx _ hy he => hi hx hy (sub_left_injective he)
  image := by rw [image_image]
  center := sub_self _

variable (A : ParamArc K)

include A in
theorem zero_mem : (0 : E) ∈ K :=
  A.image.subset ⟨A.p, A.base, A.center⟩

/-- Symmetric time domain without shortening either side of the arc. -/
theorem symmetric (hp : A.p ∈ Ioo A.a A.b) :
    ∃ δ : ℝ → E, ContinuousOn δ (Icc (-1) 1) ∧ InjOn δ (Icc (-1) 1) ∧
      δ 0 = 0 ∧ δ '' Icc (-1) 1 = K := by
  let g (s : ℝ) := if s ≤ 0 then A.p + (A.p - A.a) * s else A.p + (A.b - A.p) * s
  have gc : Continuous g := by
    apply Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
    intro x hx
    change x = 0 at hx
    simp [hx]
  have gi : StrictMono g := by
    intro x y hxy
    have hl := sub_pos.mpr hp.1
    have hr := sub_pos.mpr hp.2
    unfold g
    split <;> rename_i hx <;> split <;> rename_i hy
    · exact add_lt_add_right (mul_lt_mul_of_pos_left hxy hl) _
    · exact add_lt_add_right ((mul_nonpos_of_nonneg_of_nonpos hl.le hx).trans_lt
        (mul_pos hr (not_le.mp hy))) _
    · exact absurd (hxy.le.trans hy) hx
    · exact add_lt_add_right (mul_lt_mul_of_pos_left hxy hr) _
  have ge : g '' Icc (-1) 1 = Icc A.a A.b := by
    rw [gc.continuousOn.image_Icc_of_monotoneOn (by norm_num) (gi.monotone.monotoneOn _)]
    have h₁ : g (-1) = A.a := by norm_num [g]
    have h₂ : g 1 = A.b := by norm_num [g]
    rw [h₁, h₂]
  have gs : MapsTo g (Icc (-1) 1) (Icc A.a A.b) := fun _ hx => ge.subset (mem_image_of_mem _ hx)
  refine ⟨A.k ∘ g, A.cont.comp gc.continuousOn gs, A.inj.comp gi.injective.injOn gs,
    ?_, ?_⟩
  · simp [g, A.center]
  · rw [image_comp, ge, A.image]

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem window (h : DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    (hp : A.p ∈ Ioo A.a A.b) (hm : marked K = ∅) (hw : ¬FlatAt K 0) :
    ∃ w : Window K, Nonempty (Coordinates w) := by
  obtain ⟨δ,hc,hi,he,hs⟩ := A.symmetric hp
  have hem : marked (δ '' Icc (-1) 1) = ∅ := hs.symm ▸ hm
  have hn : ¬FlatAt (δ '' Icc (-1) 1) (δ 0) := by rwa [hs,he]
  have ht : (0 : ℝ) ∈ Icc (-1) 1 := by simp
  obtain ⟨c⟩ := h.crossing hd one_pos hc hi (fiber_encard_le_two hi ht hem) hn
  have eq : Crossing.arc δ 1 = K := by simp [Crossing.arc, he, hs]
  have win := c.window_coords one_pos hc hi hem
  rwa [eq] at win

omit [FiniteDimensional ℝ E] in
theorem wild_centered {f : ℝ → E} {a b t : ℝ} (ht : t ∈ Icc a b)
    (hc : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hw : ∀ u ∈ Ioo a b, ¬FlatAt (f '' Icc a b) (f u)) :
    ∀ u ∈ Ioo a b, ¬FlatAt ((fun x => x - f t) '' (f '' Icc a b))
      ((centered ht hc hi).k u) := by
  intro u hu hflat
  let e := (Homeomorph.subRight (f t)).toOpenPartialHomeomorph
  apply hw u hu
  apply Rays.pull_flat e (fun _ _ => trivial) (show f u ∈ e.source from trivial)
  exact hflat

end
end Quadrisecants.Family.ParamArc
