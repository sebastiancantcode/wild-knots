module

public import Product.Region
public import Product.Transfer

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

/-!
# Sliding the closed obstacles of a track

The complementary motion is in the opposite direction from the desired
retraction. We drive the track away from the chosen collar until it has
left the time interval. Off the track we only need a small continuous
extension. The height coordinate stays fixed throughout this homotopy.
-/

namespace WildKnot.ProductTrack
variable {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable [FiniteDimensional ℝ WZ]
open Set Topology unitInterval Singular Filter
noncomputable section

theorem region_open (f : C(I,C(N,WZ))) (q : Charts.AngularAxis WZ) (b ε : ℝ) :
    IsOpen (region f q b ε) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨h,hI,⟨hq,hf⟩,hε⟩ := hp
  have c : Continuous (fun y : (E WZ) => point y.2) := point_cont.comp continuous_snd
  have ca : ContinuousAt (fun y : (E WZ) => q.angle (point y.2)) p :=
    (q.continuousAt hq).comp_of_eq c.continuousAt rfl
  have cf : Continuous (fun y : (E WZ) => (f (clip y.2.1),point y.2)) :=
    (f.continuous.comp (clip_cont.comp continuous_snd.fst)).prodMk c
  have ha : ContinuousAt (fun y : (E WZ) => dist (y.1 : Angle) (q.angle (point y.2))) p :=
    (show ContinuousAt (fun y : (E WZ) => (y.1 : Angle)) p from
      ((AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst).continuousAt).dist ca
  exact (continuous_fst.continuousAt.eventually (lt_mem_nhds h)).and
    ((continuous_snd.fst.continuousAt.eventually (isOpen_Ioo.eventually_mem hI)).and
    (((c.continuousAt.eventually (q.isOpen.eventually_mem hq)).and
    (cf.continuousAt.eventually (open_free.eventually_mem hf))).and
    (ha.eventually (gt_mem_nhds hε))))

theorem cap_open (f : C(I,C(N,WZ))) (q : Charts.AngularAxis WZ) (e : Bool) (b ε : ℝ) :
    IsOpen (cap f q e b ε) := by
  apply (region_open f q b ε).inter (t := {y : (E WZ) | collar e y.2.1})
  cases e
  · exact isOpen_lt continuous_snd.fst continuous_const
  · exact isOpen_lt continuous_const continuous_snd.fst

def advance (e : Bool) (s t : ℝ) : ℝ :=
  if e then t - s * 4 * (clip (3-t)).val else t + s * 4 * (clip (t+2)).val

@[fun_prop] theorem advance_cont (e : Bool) : Continuous (fun p : ℝ × ℝ => advance e p.1 p.2) := by
  cases e <;> simp only [advance, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem bounds (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ s * 4 * (clip t).val ∧ s * 4 * (clip t).val ≤ 4 := by
  constructor
  · exact mul_nonneg (by linarith [hs.1]) (clip t).2.1
  · exact (mul_le_of_le_one_right (by linarith [hs.1] : 0 ≤ s * 4) (clip t).2.2).trans
      (by linarith [hs.2])

theorem advance_inside (e : Bool) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : advance e s t ∈ Ioo (-2 : ℝ) 3) : t ∈ Ioo (-2 : ℝ) 3 := by
  cases e <;> simp only [advance,Bool.false_eq_true,↓reduceIte,mem_Ioo] at ht
  · have hh := (bounds s (t+2) hs).1
    constructor
    · by_contra! h
      have hz : (clip (t+2)).val = 0 := max_eq_left (min_le_of_right_le (by linarith))
      rw [hz] at ht
      linarith [ht.1]
    · linarith [ht.2]
  · have hh := (bounds s (3-t) hs).1
    constructor
    · linarith [ht.1]
    · by_contra! h
      have hz : (clip (3-t)).val = 0 := max_eq_left (min_le_of_right_le (by linarith))
      rw [hz] at ht
      linarith [ht.2]

theorem advance_collar (e : Bool) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : collar e (advance e s t)) : collar e t := by
  cases e <;> simp only [advance,collar,Bool.false_eq_true,↓reduceIte] at h ⊢
  · linarith [(bounds s (t+2) hs).1]
  · linarith [(bounds s (3-t) hs).1]

theorem escape (e : Bool) {t : ℝ} (h : advance e 1 t ∈ Ioo (-2 : ℝ) 3) :
    collar e t := by
  cases e <;> simp only [advance,collar,Bool.false_eq_true,↓reduceIte,mem_Ioo] at h ⊢
  · by_contra! h'
    have ho : (clip (t+2)).val = 1 := by
      change max (0 : ℝ) (min _ _) = _
      rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    rw [ho] at h
    linarith [h.2]
  · by_contra! h'
    have ho : (clip (3-t)).val = 1 := by
      change max (0 : ℝ) (min _ _) = _
      rw [min_eq_left (by linarith),max_eq_right zero_le_one]
    rw [ho] at h
    linarith [h.1]

abbrev Extension := C((I × I) × WZ,WZ)

def motion (M : Extension (WZ := WZ)) (e : Bool) : C(ℝ × (E WZ),(E WZ)) where
  toFun p :=
    let t := p.2.2.1
    let u := advance e p.1 t
    let y := M ((clip t,clip u),point p.2.2)
    (p.2.1,u,y)
  continuous_toFun := by
    have c : Continuous (fun p : ℝ × (E WZ) => advance e p.1 p.2.2.1) :=
      (advance_cont e).comp (continuous_fst.prodMk continuous_snd.snd.fst)
    dsimp only
    fun_prop

variable {f : C(I,C(N,WZ))} {q : Charts.AngularAxis WZ} {M : Extension (WZ := WZ)} {η : ℝ}
    (start : ∀ t x, M ((t,t),x) = x)
    (onK : ∀ t u z, M ((t,u),f t z) = f u z)
    (small : ∀ t u x, dist (M ((t,u),x)) x < 1)
    (angle : ∀ t u x, M ((t,u),x) ∈ q.domain → x ∈ q.domain ∧
      dist (q.angle (M ((t,u),x))) (q.angle x) < η/2)

include onK angle in
theorem backward (e : Bool) {p : (E WZ)} {s b : ℝ} (hs : s ∈ Icc (0:ℝ) 1)
    (h : atTime (motion M e) s p ∈ region f q b (η/2)) : p ∈ region f q b η := by
  let t := p.2.1
  let u := advance e s t
  let x := point p.2
  obtain ⟨hb,ht,⟨hq,hf⟩,hd⟩ := h
  obtain ⟨hx,ha⟩ := angle (clip t) (clip u) x hq
  refine ⟨hb,advance_inside e hs ht,⟨hx,?_⟩,?_⟩
  · rintro ⟨z,hz⟩
    exact hf ⟨z, (onK (clip t) (clip u) z).symm.trans
      (congrArg (fun w => M ((clip t,clip u),w)) hz)⟩
  · exact (dist_triangle _ _ _).trans_lt ((add_lt_add hd ha).trans_eq (add_halves η))

include small in
theorem shift_bound (e : Bool) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) (p : (E WZ)) :
    ‖atTime (motion M e) s p - p‖ < 5 := by
  have hc := small (clip p.2.1) (clip (advance e s p.2.1)) (point p.2)

  have ht : |advance e s p.2.1 - p.2.1| < 5 := by
    rw [abs_lt]
    cases e <;> simp only [advance,Bool.false_eq_true,↓reduceIte]
    · constructor <;> linarith [(bounds s (p.2.1+2) hs).1,(bounds s (p.2.1+2) hs).2]
    · constructor <;> linarith [(bounds s (3-p.2.1) hs).1,(bounds s (3-p.2.1) hs).2]
  rw [← dist_eq_norm,Prod.dist_eq,max_lt_iff,Prod.dist_eq,max_lt_iff]
  exact ⟨by change dist p.1 p.1 < 5; simp,by rw [Real.dist_eq]; exact ht,
    hc.trans (by norm_num)⟩
end
end WildKnot.ProductTrack
