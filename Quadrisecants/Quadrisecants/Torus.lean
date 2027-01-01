import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Nonhorizontal quadrisecants of Jin's torus trefoil

All algebra is over the reals. A line with nonconstant height can be written
as two affine functions of height. Four hits provide a quartic and two
polynomial remainder identities. Their cubic and quadratic coefficients
determine the line up to a half-turn about the vertical axis.
-/

namespace Quadrisecants.Torus

/-- At a hit, this recovers the cosine of the meridional angle. -/
def Q (a b c z : ℝ) := a * z^2 + b * z + c

/-- The quartic whose real roots include the heights of all hits. -/
def F (a b c z : ℝ) := Q a b c z ^ 2 + z^2 - 1

/-- Scaled cubic coefficients of the real and imaginary remainders. -/
def realCubic (a b c : ℝ) :=
  b * (21*a^2 + 8*a*c - 32*a - 4*b^2 + 12)

def imagCubic (a b c : ℝ) :=
  12*a^3 - 23*a^2 + 16*a - 4 + 8*a*(2*a-1)*c + (12-16*a)*b^2

/-- A nonzero linear coefficient forces the constant in the completed
square for the second derivative to be positive. -/
theorem positive_curvature {a b c : ℝ} (hb : b ≠ 0)
    (hr : realCubic a b c = 0) (hi : imagCubic a b c = 0) :
    0 < 4*a*c + 2 - b^2 := by
  unfold realCubic at hr
  unfold imagCubic at hi
  have hr' := (mul_eq_zero.mp hr).resolve_left hb
  have h : (1-a) * ((3*a-2)^2 + 2*a*c) = 0 := by
    linear_combination hi / 8 + (3 - 4*a) * hr' / 8
  rcases mul_eq_zero.mp h with h | h
  · have ha : a = 1 := by linarith
    subst a
    nlinarith [sq_nonneg b]
  · have hs : 0 < -(3*a-2)*(5*a-2) := by
      linarith [sq_pos_of_ne_zero hb]
    have ha : 2 < 5*a := by
      by_contra! hh
      have h1 : 0 ≤ -(3*a-2) := by linarith
      linarith [mul_nonneg h1 (sub_nonneg.mpr hh)]
    linarith

/-- Strict conservation of the sign of a second divided difference.
This is a purely algebraic replacement for applying Rolle's theorem twice. -/
theorem three_roots {a b c x y z : ℝ} (ha : 0 < a)
    (hxy : x < y) (hyz : y < z) (hx : F a b c x = 0)
    (hy : F a b c y = 0) (hz : F a b c z = 0) :
    4*a*c + 2 - b^2 < 0 := by
  have diff : ∀ s t : ℝ, s < t → F a b c s = 0 → F a b c t = 0 →
      a^2*(s^3+s^2*t+s*t^2+t^3) + 2*a*b*(s^2+s*t+t^2) +
      (2*a*c+b^2+1)*(s+t) + 2*b*c = 0 := by
    intro s t hst hs ht
    apply (mul_eq_zero.mp (show (t-s) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr hst.ne')
    unfold F Q at hs ht
    linear_combination ht - hs
  have d1 := diff x y hxy hx hy
  have d2 := diff y z hyz hy hz
  have dd : a^2*(x^2+y^2+z^2+x*y+x*z+y*z) + 2*a*b*(x+y+z) +
      (2*a*c+b^2+1) = 0 := by
    apply (mul_eq_zero.mp (show (z-x) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (hxy.trans hyz).ne')
    linear_combination d2 - d1
  have h : 0 < (2*a*x+b)^2 + (2*a*y+b)^2 := by
    have hne : 2*a*x+b ≠ 2*a*y+b := by
      exact (add_lt_add_left (mul_lt_mul_of_pos_left hxy (by linarith : 0 < 2*a)) b).ne
    rcases eq_or_ne (2*a*x+b) 0 with e | e
    · have hn : 2*a*y+b ≠ 0 := by rw [e] at hne; exact hne.symm
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hn)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero e) (sq_nonneg _)
  linarith [sq_nonneg (2*a*z+b), sq_nonneg (2*a*(x+y+z)+3*b)]

/-- The two remainder equations and three distinct roots already force
the vertical quartic to be even. -/
theorem even_quartic {a b c x y z : ℝ} (ha : 0 < a)
    (hxy : x < y) (hyz : y < z) (hx : F a b c x = 0)
    (hy : F a b c y = 0) (hz : F a b c z = 0)
    (hr : realCubic a b c = 0) (hi : imagCubic a b c = 0) :
    b = 0 := by
  by_contra hb
  exact (not_lt_of_ge (positive_curvature hb hr hi).le)
    (three_roots ha hxy hyz hx hy hz)

/-- The single admissible cubic for the leading coefficient. -/
def leadingCubic (a : ℝ) := 8*a^3 - 29*a^2 + 20*a - 4

/-- The scaled quadratic coefficient of the real remainder. -/
def realQuad (a b c : ℝ) := 5*a^4 + 21*a^3*c - 20*a^3 + 21*a^2*b^2 +
  4*a^2*c^2 - 32*a^2*c + 25*a^2 + 4*a*b^2*c - 16*a*b^2 +
  12*a*c - 16*a - 4*b^4 + 4

theorem leading_gt_one {a c z : ℝ} (ha : 0 < a) (hz : F a 0 c z = 0)
    (hs : 4*a*c + 2 - (0:ℝ)^2 < 0) (hi : imagCubic a 0 c = 0) : 1 < a := by
  have hd : 0 ≤ 4*a^2 + 4*a*c + 1 := by
    have h : 4*a^2 + 4*a*c + 1 = (2*a^2*z^2 + 2*a*c + 1)^2 := by
      unfold F Q at hz
      linear_combination -4*a^2 * hz
    rw [h]
    exact sq_nonneg _
  have ha' : 1 < 2*a := by
    by_contra! h
    linarith [mul_nonneg (sub_nonneg.mpr h) (by linarith : 0 ≤ 2*a+1)]
  have hsign : 0 < 12*a^2 - 23*a + 8 := by
    have hn : 0 < -(4*(2*a-1)*(2*a*c+1)) := by
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (by linarith) (by linarith))
    have h : -(4*(2*a-1)*(2*a*c+1)) = a * (12*a^2-23*a+8) := by
      unfold imagCubic at hi
      linear_combination -hi
    rw [h] at hn
    exact pos_of_mul_pos_right hn ha.le
  by_contra! h
  linarith [mul_nonneg (sub_nonneg.mpr ha'.le) (sub_nonneg.mpr h)]

/-- For an even quartic the two possible signs of the quadratic coefficient
leave only the negative sign and the cubic above. -/
theorem leading_constraint {a c : ℝ} (ha : 1 < a) (hi : imagCubic a 0 c = 0)
    (hq : realQuad a 0 c = -(a^3*(4*a-1)) ∨ realQuad a 0 c = a^3*(4*a-1)) :
    leadingCubic a = 0 ∧ realQuad a 0 c = -(a^3*(4*a-1)) := by
  unfold imagCubic at hi
  unfold realQuad at hq ⊢
  rcases hq with hq | hq
  · refine ⟨?_, hq⟩
    have h : (4*a-1)*(3*a-2)^2 * leadingCubic a = 0 := by
      unfold leadingCubic
      linear_combination (72*a^3+16*a^2*c-147*a^2-8*a*c+96*a-20) * hi -
        16*(2*a-1)^2 * hq
    exact (mul_eq_zero.mp h).resolve_left
      (mul_pos (by linarith) (sq_pos_of_pos (by linarith))).ne'
  · have h : (4*a-1)*(5*a-2)^2 * (8*a^3-13*a^2+12*a-4) = 0 := by
      linear_combination (72*a^3+16*a^2*c-147*a^2-8*a*c+96*a-20) * hi -
        16*(2*a-1)^2 * hq
    have hp : 0 < 8*a^3-13*a^2+12*a-4 := by
      linarith [sq_nonneg (a-1), pow_pos (by linarith : 0 < a-1) 3]
    exact False.elim ((mul_pos (mul_pos (by linarith : 0 < 4*a-1)
      (sq_pos_of_pos (by linarith : 0 < 5*a-2))) hp).ne' h)

private theorem leading_gt_two {a : ℝ} (ha : 1 < a) (h : leadingCubic a = 0) :
    2 < a := by
  unfold leadingCubic at h
  by_contra! hle
  linarith [sq_nonneg (a-1), mul_nonneg (sq_nonneg (a-1)) (sub_nonneg.mpr hle),
    mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr hle)]

/-- Uniqueness on the admissible interval, by a positive first divided
difference rather than an invocation of Descartes' rule. -/
theorem leading_unique {a d : ℝ} (ha : 1 < a) (hd : 1 < d)
    (h : leadingCubic a = 0) (k : leadingCubic d = 0) : a = d := by
  have ha' := leading_gt_two ha h
  have hd' := leading_gt_two hd k
  have hp : 0 < 8*(a^2+a*d+d^2)-29*(a+d)+20 := by
    linarith [sq_nonneg (a-2), sq_nonneg (d-2),
      mul_pos (sub_pos.mpr ha') (sub_pos.mpr hd')]
  have hprod : (a-d)*(8*(a^2+a*d+d^2)-29*(a+d)+20) = 0 := by
    unfold leadingCubic at h k
    linear_combination h - k
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hp.ne')

theorem constant_unique {a c d : ℝ} (ha : 1 < a)
    (hc : imagCubic a 0 c = 0) (hd : imagCubic a 0 d = 0) : c = d := by
  have h : (8*a*(2*a-1))*(c-d) = 0 := by
    unfold imagCubic at hc hd
    linear_combination hc - hd
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left
    (mul_pos (by linarith : 0 < 8*a) (by linarith : 0 < 2*a-1)).ne')

/-- Real and imaginary parts of the square of the horizontal coordinate,
after using the unit-circle relation. -/
def realPart (a b c z : ℝ) :=
  ((5-z^2)*Q a b c z + 4*(1-z^2))*(1-4*z^2)

def imagPart (a b c z : ℝ) :=
  (5-z^2+4*Q a b c z)*z*(3-4*z^2)

def imagQuad (a b c : ℝ) :=
  4*b*(3*a^3-4*a*b^2+2*a*c-4*a+2*b^2+2)

def imagLinear (a b c : ℝ) :=
  12*a^3*c + 15*a^3 + 16*a^2*c^2 - 16*a^2 - 32*a*b^2*c -
  4*a*c^2 + 4*a + 16*b^2*c

private def realLinear (a b c : ℝ) :=
  b*(5*a^3+42*a^2*c+12*a*c^2-32*a*c-4*a-8*b^2*c+8*c)

private def realConstant (a b c : ℝ) :=
  5*a^3*c+4*a^3+21*a^2*c^2-21*a^2+4*a*c^3-16*a*c^2-4*a*c+
  16*a-4*b^2*c^2+4*b^2+4*c^2-4

private def imagConstant (a b c : ℝ) := -8*b*(2*a-1)*(c-1)*(c+1)

private def cubic (p q r s z : ℝ) := p*z^3 + q*z^2 + r*z + s

/-- Exact remainder identities scaled by the cube of the leading
coefficient of Q, so polynomial division needs no field inverses. -/
private theorem real_remainder (a b c z : ℝ) :
    a^3 * realPart a b c z =
    (4*a^2*z^2-21*a^2-4*a*b*z-4*a*c+16*a+4*b^2-4) * F a b c z +
    cubic (a*realCubic a b c) (realQuad a b c) (realLinear a b c) (realConstant a b c) z := by
  unfold cubic realCubic realQuad realLinear realConstant realPart F Q
  ring

private theorem imag_remainder (a b c z : ℝ) :
    a^3 * imagPart a b c z =
    (16*a*b-8*b+z*(-16*a^2+4*a)) * F a b c z +
    cubic (a*imagCubic a b c) (imagQuad a b c) (imagLinear a b c) (imagConstant a b c) z := by
  unfold cubic imagCubic imagQuad imagLinear imagConstant imagPart F Q
  ring

/-- Existence of four distinct heights, in increasing order. -/
def HasFour (P : ℝ → Prop) : Prop :=
  ∃ x y z t : ℝ, x < y ∧ y < z ∧ z < t ∧ P x ∧ P y ∧ P z ∧ P t

private theorem cubic_zero {p q r s : ℝ}
    (h : HasFour (fun z => cubic p q r s z = 0)) :
    p = 0 ∧ q = 0 ∧ r = 0 := by
  obtain ⟨x,y,z,t,hxy,hyz,hzt,hx,hy,hz,ht⟩ := h
  have diff : ∀ u v : ℝ, u < v → cubic p q r s u = 0 → cubic p q r s v = 0 →
      p*(u^2+u*v+v^2)+q*(u+v)+r = 0 := by
    intro u v huv hu hv
    apply (mul_eq_zero.mp (show (v-u) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr huv.ne')
    unfold cubic at hu hv
    linear_combination hv - hu
  have d1 := diff x y hxy hx hy
  have d2 := diff y z hyz hy hz
  have d3 := diff z t hzt hz ht
  have f1 : p*(x+y+z)+q = 0 := by
    apply (mul_eq_zero.mp (show (z-x) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (hxy.trans hyz).ne')
    linear_combination d2 - d1
  have f2 : p*(y+z+t)+q = 0 := by
    apply (mul_eq_zero.mp (show (t-y) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr (hyz.trans hzt).ne')
    linear_combination d3 - d2
  have hp : p = 0 := by
    apply (mul_eq_zero.mp (show (t-x) * _ = 0 from ?_)).resolve_left
      (sub_ne_zero.mpr ((hxy.trans hyz).trans hzt).ne')
    linear_combination f2 - f1
  subst p
  have hq : q = 0 := by linarith
  subst q
  exact ⟨rfl, rfl, by linarith⟩

private theorem coeffs {P : ℝ → Prop} {p q r s v w u : ℝ}
    (h : HasFour P)
    (hz : ∀ z, P z → cubic p q r s z = v*z^2+w*z+u) :
    p = 0 ∧ q = v ∧ r = w := by
  have h' : HasFour (fun z => cubic p (q-v) (r-w) (s-u) z = 0) := by
    have k : ∀ z, P z → cubic p (q-v) (r-w) (s-u) z = 0 := by
      intro z hP
      have f := hz z hP
      unfold cubic at f ⊢
      linear_combination f
    obtain ⟨x,y,z,t,hxy,hyz,hzt,hx,hy,hz',ht⟩ := h
    exact ⟨x,y,z,t,hxy,hyz,hzt,k x hx,k y hy,k z hz',k t ht⟩
  obtain ⟨hp,hq,hr⟩ := cubic_zero h'
  exact ⟨hp, sub_eq_zero.mp hq, sub_eq_zero.mp hr⟩

/-- A point of the torus trefoil on the line
$(x,y,z)=(u+vz,w+rz,z)$. The two circle coordinates are
$q=\cos\theta$ and $t=\sin\theta$. -/
def Hit (u v w r z : ℝ) : Prop :=
  ∃ q t : ℝ, q^2 + t^2 = 1 ∧ z = 2*q*t ∧
    u + v*z = 8*q^5 - 2*q^3 - 3*q ∧ w + r*z = (8*q^4 + 2*q^2 - 1)*t

/-- The elimination equations are consequences of the actual two circle
coordinates and the affine line equations. -/
theorem hit_equations {u v w r z a b c : ℝ} (h : Hit u v w r z)
    (ha : 4*a = 1+v^2+r^2) (hb : 4*b = 2*(u*v+w*r))
    (hc : 4*c = u^2+w^2-5) :
    F a b c z = 0 ∧ realPart a b c z = (u+v*z)^2-(w+r*z)^2 ∧
    imagPart a b c z = 2*(u+v*z)*(w+r*z) := by
  obtain ⟨q,t,hcircle,hz,hx,hy⟩ := h
  have hQ : Q a b c z = 2*q^2-1 := by
    have h₁ : 4 * Q a b c z = (u+v*z)^2+(w+r*z)^2+z^2-5 := by
      unfold Q
      linear_combination z^2 * ha + z * hb + hc
    rw [hx, hy, hz] at h₁
    rw [hz]
    linear_combination h₁ / 4 +
      (4*q^2+1)*(16*q^6+4*q^4-4*q^2+1)*hcircle / 4
  unfold F realPart imagPart
  rw [hQ,hx,hy,hz]
  refine ⟨?_,?_,?_⟩
  · linear_combination 4*q^2*hcircle
  · linear_combination
      (-64*q^8+128*q^6*t^2-32*q^6+192*q^4*t^2+12*q^4+1)*hcircle
  · linear_combination -8*q^3*t*(16*q^4-16*q^2*t^2+16*q^2+7)*hcircle

/-- The four heights give four zeros of each remainder after subtracting
the appropriate quadratic coming from the line. -/
theorem hit_coefficients {u v w r a b c : ℝ} (h : HasFour (Hit u v w r))
    (ha : 4*a = 1+v^2+r^2) (hb : 4*b = 2*(u*v+w*r))
    (hc : 4*c = u^2+w^2-5) :
    realCubic a b c = 0 ∧ imagCubic a b c = 0 ∧
    realQuad a b c = a^3*(v^2-r^2) ∧ imagQuad a b c = a^3*(2*v*r) ∧
    imagLinear a b c = a^3*(2*(u*r+v*w)) := by
  have eqR : ∀ z, Hit u v w r z →
      cubic (a*realCubic a b c) (realQuad a b c) (realLinear a b c) (realConstant a b c) z =
        a^3*(v^2-r^2)*z^2+a^3*(2*(u*v-w*r))*z+a^3*(u^2-w^2) := by
    intro z hhit
    obtain ⟨hf,hr,_⟩ := hit_equations hhit ha hb hc
    have he := real_remainder a b c z
    rw [hf,hr] at he
    linear_combination -he
  have eqI : ∀ z, Hit u v w r z →
      cubic (a*imagCubic a b c) (imagQuad a b c) (imagLinear a b c) (imagConstant a b c) z =
        a^3*(2*v*r)*z^2+a^3*(2*(u*r+v*w))*z+a^3*(2*u*w) := by
    intro z hhit
    obtain ⟨hf,_,hi⟩ := hit_equations hhit ha hb hc
    have he := imag_remainder a b c z
    rw [hf,hi] at he
    linear_combination -he
  obtain ⟨hr3,hr2,_⟩ := coeffs h eqR
  obtain ⟨hi3,hi2,hi1⟩ := coeffs h eqI
  have hn : a ≠ 0 := by linarith [sq_nonneg v, sq_nonneg r]
  exact ⟨(mul_eq_zero.mp hr3).resolve_left hn,
    (mul_eq_zero.mp hi3).resolve_left hn,hr2,hi2,hi1⟩

/-- All nonhorizontal quadrisecants have $x=u$ and $y=rz$, with $r$
nonzero and its square prescribed by the unique admissible cubic root.
The linear coefficient fixes the product of the two remaining parameters. -/
theorem line_constraints {u v w r a b c : ℝ} (h : HasFour (Hit u v w r))
    (ha : 4*a = 1+v^2+r^2) (hb : 4*b = 2*(u*v+w*r))
    (hc : 4*c = u^2+w^2-5) :
    b = 0 ∧ 1 < a ∧ leadingCubic a = 0 ∧ imagCubic a 0 c = 0 ∧
    v = 0 ∧ w = 0 ∧ r ≠ 0 ∧ 4*a = 1+r^2 ∧
    imagLinear a 0 c = a^3*(2*(u*r)) := by
  obtain ⟨hr3,hi3,hr2,hi2,hi1⟩ := hit_coefficients h ha hb hc
  have hpos : 0 < a := by linarith [sq_nonneg v, sq_nonneg r]
  obtain ⟨x,y,z,_,hxy,hyz,_,hx,hy,hz,_⟩ := h
  have fx := (hit_equations hx ha hb hc).1
  have fy := (hit_equations hy ha hb hc).1
  have fz := (hit_equations hz ha hb hc).1
  have hb0 := even_quartic hpos hxy hyz fx fy fz hr3 hi3
  have hs := three_roots hpos hxy hyz fx fy fz
  subst b
  have hl := leading_gt_one hpos fx hs hi3
  have hn := (pow_pos hpos 3).ne'
  have hvr : v*r = 0 := by
    have he : a^3*(2*(v*r)) = 0 := by
      unfold imagQuad at hi2
      linear_combination -hi2
    have hv := (mul_eq_zero.mp he).resolve_left hn
    linarith
  have hq : realQuad a 0 c = -(a^3*(4*a-1)) ∨ realQuad a 0 c = a^3*(4*a-1) := by
    rcases mul_eq_zero.mp hvr with hv | hr
    · left
      subst v
      linear_combination hr2 + a^3 * ha
    · right
      subst r
      linear_combination hr2 - a^3 * ha
  obtain ⟨hroot,hneg⟩ := leading_constraint hl hi3 hq
  have hv : v = 0 := by
    have he : a^3*(2*v^2) = 0 := by
      linear_combination hneg - hr2 - a^3 * ha
    have hv' := (mul_eq_zero.mp he).resolve_left hn
    by_contra hnv
    linarith [sq_pos_of_ne_zero hnv]
  subst v
  have hr : r ≠ 0 := by
    intro hzero
    subst r
    linarith
  have hw := (mul_eq_zero.mp (show w*r = 0 by linarith)).resolve_right hr
  subst w
  exact ⟨rfl, hl, hroot, hi3, rfl, rfl, hr, by linarith, by linarith⟩

private theorem params {u v w r : ℝ} (h : HasFour (Hit u v w r)) :
    ∃ a c : ℝ, 1 < a ∧ leadingCubic a = 0 ∧ imagCubic a 0 c = 0 ∧
    v = 0 ∧ w = 0 ∧ r ≠ 0 ∧ 4*a = 1+r^2 ∧
    imagLinear a 0 c = a^3*(2*(u*r)) := by
  let a := (1+v^2+r^2)/4
  let b := (2*(u*v+w*r))/4
  let c := (u^2+w^2-5)/4
  exact ⟨a,c,(line_constraints h (show 4*a = _ by unfold a; ring)
    (show 4*b = _ by unfold b; ring) (show 4*c = _ by unfold c; ring)).2⟩

/-- Any two nonhorizontal lines with four distinct trefoil hits coincide
or are exchanged by the half-turn $(x,y,z) \mapsto (-x,-y,z)$. -/
theorem nonhorizontal_unique {u v w r u' v' w' r' : ℝ}
    (h : HasFour (Hit u v w r)) (h' : HasFour (Hit u' v' w' r')) :
    (u = u' ∧ v = v' ∧ w = w' ∧ r = r') ∨
    (u = -u' ∧ v = -v' ∧ w = -w' ∧ r = -r') := by
  obtain ⟨a,c,ha,hpol,hi,hv,hw,hr,hs,hpr⟩ := params h
  obtain ⟨d,e,hd,hpol',hi',hv',hw',_,hs',hpr'⟩ := params h'
  have had := leading_unique ha hd hpol hpol'
  subst d
  have hce := constant_unique ha hi hi'
  subst e
  have hprod : u*r = u'*r' := by
    have ht : a^3*(2*(u*r-u'*r')) = 0 := by
      linear_combination hpr' - hpr
    have he := (mul_eq_zero.mp ht).resolve_left (pow_pos (by linarith : 0 < a) 3).ne'
    linarith
  have hsqr : (r-r')*(r+r') = 0 := by linarith
  rcases mul_eq_zero.mp hsqr with hr' | hr'
  · have he := sub_eq_zero.mp hr'
    subst r'
    have hu : (u-u')*r = 0 := by linear_combination hprod
    exact Or.inl ⟨sub_eq_zero.mp ((mul_eq_zero.mp hu).resolve_right hr),
      hv.trans hv'.symm, hw.trans hw'.symm, rfl⟩
  · have he : r' = -r := by linarith
    rw [he] at hprod
    have hu : (u+u')*r = 0 := by linear_combination hprod
    have huu := (mul_eq_zero.mp hu).resolve_right hr
    exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩

end Quadrisecants.Torus
