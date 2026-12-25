module

public import WildKnot.SingularRetraction

@[expose] public section

/-!
# A collar comparison

A homotopy fixes the inner cylinder of radius c and expands the portion
outside radius r onto the unit side wall while raising it by a constant
height. For any closed obstacle inside radius c, this transfers relative
acyclicity from a pair of open complements to a pair in the closed disk.
-/

open Set

namespace WildKnot.Singular
noncomputable section

/-- A collar of the unit disk, with a nonnegative shift of the side wall. -/
structure Collar where
  c : ℝ
  r : ℝ
  s : ℝ
  positive : 0 < c
  inner : c < r
  outer : r < 1
  shift : 0 ≤ s

namespace Collar

variable (D : Collar)

def weight (z : ℂ) : ℝ := min 1 (max 0 ((‖z‖ - D.c) / (D.r - D.c)))

theorem weight_mem (z : ℂ) : D.weight z ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

theorem weight_zero {z : ℂ} (h : ‖z‖ ≤ D.c) : D.weight z = 0 := by
  have h' := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr D.inner.le)
  rw [weight,max_eq_left h',min_eq_right zero_le_one]

theorem weight_one {z : ℂ} (h : D.r ≤ ‖z‖) : D.weight z = 1 := by
  apply min_eq_left
  exact le_max_of_le_right ((one_le_div (sub_pos.mpr D.inner)).mpr (sub_le_sub h le_rfl))

def deform : C(ℝ × (ℝ × ℂ), ℝ × ℂ) where
  toFun p :=
    let u := p.1 * D.weight p.2.2
    (p.2.1 + u*D.s, (1-u + u/(max D.c ‖p.2.2‖)) • p.2.2)
  continuous_toFun := by
    have hd (p : ℝ × (ℝ × ℂ)) : max D.c ‖p.2.2‖ ≠ 0 :=
      (D.positive.trans_le (le_max_left _ _)).ne'
    have hu : Continuous fun p : ℝ × (ℝ × ℂ) => p.1 * D.weight p.2.2 := by
      unfold weight
      fun_prop
    exact (continuous_snd.fst.add (hu.mul continuous_const)).prodMk
      (((continuous_const.sub hu).add (hu.div₀ (continuous_const.max continuous_snd.snd.norm) hd)).smul
        continuous_snd.snd)

theorem start (x : ℝ × ℂ) : D.deform (0,x) = x := by
  simp [deform]

variable {t : ℝ} {x : ℝ × ℂ}

theorem fixed (h : ‖x.2‖ ≤ D.c) : atTime D.deform t x = x := by
  simp [atTime,deform,D.weight_zero h]

theorem height (ht : t ∈ Icc (0:ℝ) 1) : x.1 ≤ (atTime D.deform t x).1 :=
  le_add_of_nonneg_right (mul_nonneg (mul_nonneg ht.1 (D.weight_mem x.2).1) D.shift)

theorem radius (ht : t ∈ Icc (0:ℝ) 1) (h : D.c < ‖x.2‖) :
    ‖(atTime D.deform t x).2‖ = (1-t*D.weight x.2)*‖x.2‖ + t*D.weight x.2 := by
  have hn : 0 < ‖x.2‖ := D.positive.trans h
  have ha := mul_nonneg ht.1 (D.weight_mem x.2).1
  have hb := (mul_le_of_le_one_left (D.weight_mem x.2).1 ht.2).trans (D.weight_mem x.2).2
  change ‖(1-t*D.weight x.2 + t*D.weight x.2/(max D.c ‖x.2‖)) • x.2‖ = _
  rw [max_eq_right h.le,norm_smul,Real.norm_of_nonneg
    (add_nonneg (sub_nonneg.mpr hb) (div_nonneg ha hn.le)),add_mul,div_mul_cancel₀ _ hn.ne']

theorem outside (ht : t ∈ Icc (0:ℝ) 1) (h : D.c < ‖x.2‖) :
    D.c < ‖(atTime D.deform t x).2‖ := by
  rw [D.radius ht h]
  have ha := mul_nonneg ht.1 (D.weight_mem x.2).1
  have hb := (mul_le_of_le_one_left (D.weight_mem x.2).1 ht.2).trans (D.weight_mem x.2).2
  have hc := D.inner.trans D.outer
  rcases hb.eq_or_lt with hb|hb
  · rw [hb,sub_self,zero_mul,zero_add]; exact hc
  nlinarith [mul_pos (sub_pos.mpr hb) (sub_pos.mpr h),mul_nonneg ha (sub_nonneg.mpr hc.le)]

theorem inside (ht : t ∈ Icc (0:ℝ) 1) (h : ‖x.2‖ ≤ 1) :
    ‖(atTime D.deform t x).2‖ ≤ 1 := by
  rcases le_or_gt ‖x.2‖ D.c with h'|h'
  · rw [D.fixed h']; exact h
  rw [D.radius ht h']
  have hb := (mul_le_of_le_one_left (D.weight_mem x.2).1 ht.2).trans (D.weight_mem x.2).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]

theorem finish (h : D.r ≤ ‖x.2‖) :
    (atTime D.deform 1 x).1 = x.1 + D.s ∧ ‖(atTime D.deform 1 x).2‖ = 1 := by
  have hr := D.radius (t := 1) ⟨zero_le_one,le_rfl⟩ (x := x) (D.inner.trans_le h)
  rw [hr]
  simp [atTime,deform,D.weight_one h]

/-- The open upper region minus the obstacle. -/
def region (b : ℝ) (A : Set (ℝ × ℂ)) := {x | b < x.1 ∧ x ∉ A}

/-- Restriction to the unit disk. -/
def disk (b : ℝ) (A : Set (ℝ × ℂ)) := {x | x ∈ region b A ∧ ‖x.2‖ ≤ 1}

/-- The complement of the closed inner cylinder. -/
def shell (b r : ℝ) : Set (ℝ × ℂ) := {x | b < x.1 ∧ r < ‖x.2‖}

/-- The unit side wall. -/
def wall (a : ℝ) : Set (ℝ × ℂ) := {x | a < x.1 ∧ ‖x.2‖ = 1}

theorem stay {b : ℝ} {A : Set (ℝ × ℂ)} (hA : ∀ y ∈ A, b < y.1 → ‖y.2‖ ≤ D.c)
    (ht : t ∈ Icc (0:ℝ) 1) (hx : x ∈ region b A) :
    atTime D.deform t x ∈ region b A := by
  have hb := hx.1.trans_le (D.height ht)
  refine ⟨hb,?_⟩
  rcases le_or_gt ‖x.2‖ D.c with h|h
  · rw [D.fixed h]; exact hx.2
  exact fun hy => (D.outside ht h).not_ge (hA _ hy hb)

theorem transfer {b : ℝ} {A : Set (ℝ × ℂ)} (hA : ∀ y ∈ A, b < y.1 → ‖y.2‖ ≤ D.c)
    {n : ℕ} (h : RelativeVanish n (region b A) (shell b D.r)) :
    RelativeVanish n (disk b A) (wall (b+D.s)) := by
  apply h.retract (A := disk b A) (B := wall (b+D.s)) (fun _ hx => hx.1) _ D.deform D.start
  · intro x hx
    refine ⟨D.stay hA ⟨zero_le_one, le_rfl⟩ hx,?_⟩
    rcases le_or_gt ‖x.2‖ 1 with hx|hx
    · exact D.inside ⟨zero_le_one, le_rfl⟩ hx
    exact (D.finish (D.outer.trans hx).le).2.le
  · intro x hx
    obtain ⟨ha,hr⟩ := D.finish (x := x) hx.2.le
    exact ⟨ha.symm ▸ add_lt_add_left hx.1 D.s,hr⟩
  · exact fun t ht x hx => ⟨D.stay hA ht hx.1,D.inside ht hx.2⟩
  · intro t ht x hx
    refine ⟨hx.1.trans_le (D.height ht),?_⟩
    rw [D.radius ht ((D.inner.trans D.outer).trans_eq hx.2.symm),hx.2,mul_one,sub_add_cancel]
  · intro x hx
    exact ⟨(le_add_of_nonneg_right D.shift).trans_lt hx.1,D.outer.trans_eq hx.2.symm⟩

end Collar
end
end WildKnot.Singular
