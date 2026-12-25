module

public import WildKnot.PathBarClasp
public import WildKnot.Window

@[expose] public section

/-!
# Local Euclidean coordinates at the meridional seam

The nonnegative representative X has the seam at zero. Displacements,
in contrast, are taken in a centered interval and vary continuously at
the diagonal, including at the seam itself.
-/

namespace WildKnot.Clasp.Wall
open Topology Filter
noncomputable section

def X (p : Complement) : ℝ :=
  100 * ((AddCircle.equivIco (1:ℝ) 0) (p.val.1 - ((1/2:ℝ):Angle))).val

theorem X_bound (p : Complement) : 0 ≤ X p ∧ X p < 100 := by
  have h := ((AddCircle.equivIco (1:ℝ) 0) (p.val.1 - ((1/2:ℝ):Angle))).property
  unfold X
  constructor <;> linarith [h.1,h.2]

theorem X_eq (p : Complement) : (((X p + 50) / 100 : ℝ) : Angle) = p.val.1 := by
  let x := p.val.1 - ((1/2:ℝ):Angle)
  have h : (X p + 50) / 100 = ((AddCircle.equivIco (1:ℝ) 0) x).val + 1/2 := by
    unfold X x
    ring
  rw [h, AddCircle.coe_add, AddCircle.coe_equivIco]
  exact sub_add_cancel _ _

def Y (p : Complement) : ℝ := 50*p.val.2.val.re
def Z (p : Complement) : ℝ := 50*p.val.2.val.im

theorem Y_cont : Continuous Y :=
  continuous_const.mul (Complex.continuous_re.comp
    (continuous_subtypeVal.comp continuous_subtypeVal.snd))

theorem Z_cont : Continuous Z :=
  continuous_const.mul (Complex.continuous_im.comp
    (continuous_subtypeVal.comp continuous_subtypeVal.snd))

theorem Y_bound (p : Complement) : -100 < Y p ∧ Y p < 100 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm p.val.2.val).trans (Standard.norm_le _))
  unfold Y
  constructor <;> linarith [h.1,h.2]

theorem Z_bound (p : Complement) : Z p < 100 := by
  have h := abs_le.mp ((Complex.abs_im_le_norm p.val.2.val).trans (Standard.norm_le _))
  unfold Z
  linarith [h.2]

def delta (p q : Complement) : ℝ × ℝ :=
  (100 * Window.diff (Cyclic.angle q - Cyclic.angle p),Y q - Y p)

theorem delta_snd (p q : Complement) : (delta p q).2 = Y q - Y p := rfl

theorem delta_zero (p : Complement) : delta p p = (0,0) := by
  have hd : Window.diff 0 = 0 := abs_eq_zero.mp (by rw [Window.diff_norm,norm_zero])
  simp [delta,hd]

theorem delta_cont (p : Complement) : ContinuousAt (delta p) p := by
  have h : ‖Cyclic.angle p - Cyclic.angle p‖ < 1/2 := by simp
  have hc := (Window.diff_cont h).comp_of_eq
    (Cyclic.angle.continuous.sub (continuous_const (y := Cyclic.angle p))).continuousAt
    (x := p) rfl
  exact (continuousAt_const.mul hc).prodMk_nhds (Y_cont.continuousAt.sub continuousAt_const)

theorem delta_coe (p q : Complement) :
    (((delta p q).1 / 100 : ℝ) : Angle) = Cyclic.angle q - Cyclic.angle p := by
  change ((100 * Window.diff _ / 100 : ℝ) : Angle) = _
  rw [mul_div_cancel_left₀ _ (by norm_num : (100:ℝ) ≠ 0),Window.diff_coe]

theorem exact_small {x y : ℝ} (h : ((x/100 : ℝ) : Angle) = ((y/100 : ℝ) : Angle))
    (lo : y - 100 < x) (hi : x < y + 100) : x = y := by
  obtain ⟨k,hk⟩ := (angle_eq _ _).mp h
  have hl : (-1:ℝ) < k := by linarith
  have hu : (k:ℝ) < 1 := by linarith
  have hl' : -1 < k := by exact_mod_cast hl
  have hu' : k < 1 := by exact_mod_cast hu
  rw [show k = 0 by omega,Int.cast_zero] at hk
  linarith

theorem delta_small (p : Complement) : ∀ᶠ q in 𝓝 p, |(delta p q).1| < 1 :=
  ((delta_cont p).fst.abs.tendsto.eventually (gt_mem_nhds (by rw [delta_zero]; norm_num)))

theorem delta_add (p : Complement) :
    ∀ᶠ q in 𝓝 p, ∀ᶠ r in 𝓝 q, delta p r = delta p q + delta q r := by
  filter_upwards [(eventually_eventually_nhds.mpr (delta_small p)),delta_small p] with q hq hs
  filter_upwards [hq,delta_small q] with r hr ht
  refine Prod.ext ?_ ?_
  · change (delta p r).1 = (delta p q).1 + (delta q r).1
    apply exact_small
    · rw [add_div,AddCircle.coe_add,delta_coe,delta_coe,delta_coe]
      abel
    · linarith [(abs_lt.mp hs).2,(abs_lt.mp ht).2,(abs_lt.mp hr).1]
    · linarith [(abs_lt.mp hs).1,(abs_lt.mp ht).1,(abs_lt.mp hr).2]
  · simp [delta]

theorem X_solve (q : Complement) {x : ℝ} (hx : 0 ≤ x) (hx' : x < 100)
    (h : (((x + 50)/100 : ℝ) : Angle) = q.val.1) : X q = x := by
  have e := exact_small ((X_eq q).trans h.symm)
    (by linarith [(X_bound q).1]) (by linarith [(X_bound q).2])
  exact add_right_cancel e

theorem X_near (p : Complement) :
    ∀ᶠ q in 𝓝 p, X q = X p + (delta p q).1 ∨
      (X p = 0 ∧ (delta p q).1 < 0 ∧ -1 < (delta p q).1 ∧
        X q = (delta p q).1 + 100) := by
  have hc := (continuousAt_const (y := X p)).add (delta_cont p).fst
  have hh : X p + (delta p p).1 < 100 := by simpa [delta_zero] using (X_bound p).2
  have hl : ∀ᶠ q in 𝓝 p, X p = 0 ∨ 0 < X p + (delta p q).1 := by
    rcases (X_bound p).1.eq_or_lt with h|h
    · exact Eventually.of_forall (fun _ => .inl h.symm)
    · exact (hc.tendsto.eventually (lt_mem_nhds
        (by simpa [delta_zero] using h : 0 < X p + (delta p p).1))).mono fun _ h => .inr h
  filter_upwards [hc.tendsto.eventually (gt_mem_nhds hh),hl,delta_small p] with q hu hv hs
  have h : (((X p + (delta p q).1 + 50)/100 : ℝ) : Angle) = q.val.1 := by
    rw [add_right_comm,add_div,AddCircle.coe_add,X_eq,delta_coe]
    exact add_sub_cancel _ _
  by_cases hx : 0 ≤ X p + (delta p q).1
  · exact Or.inl (X_solve q hx hu h)
  have he := hv.resolve_right (not_lt.mpr (le_of_not_ge hx))
  rw [he,zero_add] at hx h
  refine Or.inr ⟨he,lt_of_not_ge hx,(abs_lt.mp hs).1,
    X_solve q (by linarith [(abs_lt.mp hs).1]) (by linarith) ?_⟩
  rw [show ((delta p q).1 + 100 + 50)/100 = ((delta p q).1 + 50)/100 + 1 by ring]
  simpa using h

theorem delta_lift (p : C(unitInterval, Complement)) (a : C(unitInterval, ℝ))
    (ha : ∀ t, (a t : Angle) = Cyclic.angle (p t)) (t : unitInterval) :
    ∀ᶠ s in 𝓝 t, (delta (p t) (p s)).1 = 100 * (a s - a t) := by
  have h : Continuous (fun s => |100 * (a s - a t)|) := by fun_prop
  filter_upwards [(p.continuous.tendsto t).eventually (delta_small (p t)),
    (h.tendsto t).eventually (gt_mem_nhds (by simp : |100 * (a t - a t)| < 1))] with s hs ht
  apply exact_small
  · rw [delta_coe,mul_div_cancel_left₀ _ (by norm_num : (100:ℝ) ≠ 0),AddCircle.coe_sub,ha,ha]
  · linarith [(abs_lt.mp hs).1,(abs_lt.mp ht).2]
  · linarith [(abs_lt.mp hs).2,(abs_lt.mp ht).1]

end
end WildKnot.Clasp.Wall
