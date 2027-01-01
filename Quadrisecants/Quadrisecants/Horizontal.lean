import Quadrisecants.Witness

/-!
# Horizontal sections of the torus trefoil

At fixed height the squared first coordinates on the source circle are
complementary or equal. Distinct points of one class are antipodes. Convexity
of the projected squared radius excludes unequal classes at the two ends of
a four-hit segment. The resulting antipodal pairs have opposite signed areas.
-/

namespace Quadrisecants.Horizontal
open Quadrisecants.Witness
noncomputable section

/-- Twice the signed area of the source triangle in the displayed order. -/
def area (a d b : ℝ × ℝ) : ℝ :=
  (d.1-a.1)*(b.2-a.2) - (d.2-a.2)*(b.1-a.1)

def radiusSq (a : ℝ × ℝ) : ℝ := X a.1 ^ 2 + Y a.1 a.2 ^ 2

lemma radius_formula {a : ℝ × ℝ} (ha : a.1^2 + a.2^2 = 1) :
    radiusSq a = (1 + 2*a.1^2)^2 := by
  unfold radiusSq X Y
  linear_combination (8*a.1^4 + 2*a.1^2 - 1)^2 * ha

lemma two_classes {a b : ℝ × ℝ}
    (ha : a.1^2 + a.2^2 = 1) (hb : b.1^2 + b.2^2 = 1)
    (hz : Z a.1 a.2 = Z b.1 b.2) :
    a.1^2 = b.1^2 ∨ a.1^2 + b.1^2 = 1 := by
  have hp : (a.1^2 - b.1^2) * (a.1^2 + b.1^2 - 1) = 0 := by
    unfold Z at hz
    linear_combination a.1^2 * ha - b.1^2 * hb - (a.1*a.2 + b.1*b.2) / 2 * hz
  exact (mul_eq_zero.mp hp).imp sub_eq_zero.mp sub_eq_zero.mp

lemma antipodes {a b : ℝ × ℝ}
    (ha : a.1^2 + a.2^2 = 1) (hb : b.1^2 + b.2^2 = 1)
    (hne : a ≠ b) (hz : Z a.1 a.2 = Z b.1 b.2) (hs : a.1^2 = b.1^2) :
    b = (-a.1, -a.2) := by
  have hx : (b.1-a.1)*(b.1+a.1) = 0 := by linear_combination -hs
  have hy : (b.2-a.2)*(b.2+a.2) = 0 := by linear_combination hb - ha + hs
  have hxy : (b.1-a.1)*(b.2+a.2) + (b.2-a.2)*(b.1+a.1) = 0 := by
    unfold Z at hz
    linear_combination -hz
  by_cases h : b.1 = a.1
  · have e : b.2-a.2 ≠ 0 := sub_ne_zero.mpr (fun k => hne (Prod.ext h.symm k.symm))
    rw [sub_eq_zero.mpr h, zero_mul, zero_add] at hxy
    exact Prod.ext (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hxy).resolve_left e))
      (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hy).resolve_left e))
  · have e := sub_ne_zero.mpr h
    have ex := (mul_eq_zero.mp hx).resolve_left e
    rw [ex, mul_zero, add_zero] at hxy
    exact Prod.ext (eq_neg_of_add_eq_zero_left ex)
      (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hxy).resolve_left e))

/-- The exact quadratic remainder gives convexity even for a degenerate segment. -/
lemma radius_convex {a b d : ℝ × ℝ} {s : ℝ} (hs : 0 < s) (hu : s < 1)
    (hx : X b.1 = (1-s)*X a.1 + s*X d.1)
    (hy : Y b.1 b.2 = (1-s)*Y a.1 a.2 + s*Y d.1 d.2) :
    radiusSq b ≤ (1-s)*radiusSq a + s*radiusSq d := by
  have e : (1-s)*radiusSq a + s*radiusSq d - radiusSq b =
      s*(1-s)*((X a.1-X d.1)^2 + (Y a.1 a.2-Y d.1 d.2)^2) := by
    unfold radiusSq
    rw [hx,hy]
    ring
  apply sub_nonneg.mp
  rw [e]
  exact mul_nonneg (mul_nonneg hs.le (sub_nonneg.mpr hu.le))
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

private lemma smaller_class {a d : ℝ × ℝ}
    (ha : a.1^2 + a.2^2 = 1) (hd : d.1^2 + d.2^2 = 1)
    (hz : Z a.1 a.2 = Z d.1 d.2) (hlt : radiusSq a < radiusSq d) :
    a.1^2 + d.1^2 = 1 := by
  apply (two_classes ha hd hz).resolve_left
  intro he
  rw [radius_formula ha, radius_formula hd, he] at hlt
  exact lt_irrefl _ hlt

/-- Three distinct points cannot all be in the smaller class at one height. -/
private lemma no_three_smaller {a b c d : ℝ × ℝ}
    (ha : a.1^2 + a.2^2 = 1) (hb : b.1^2 + b.2^2 = 1)
    (hc : c.1^2 + c.2^2 = 1) (hd : d.1^2 + d.2^2 = 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hzab : Z a.1 a.2 = Z b.1 b.2) (hzac : Z a.1 a.2 = Z c.1 c.2)
    (hzad : Z a.1 a.2 = Z d.1 d.2)
    (la : radiusSq a < radiusSq d) (lb : radiusSq b < radiusSq d)
    (lc : radiusSq c < radiusSq d) : False := by
  have ea := smaller_class ha hd hzad la
  have eb := smaller_class hb hd (hzab.symm.trans hzad) lb
  have ec := smaller_class hc hd (hzac.symm.trans hzad) lc
  have nb := antipodes ha hb hab hzab (by linarith only [ea,eb])
  have nc := antipodes ha hc hac hzac (by linarith only [ea,ec])
  exact hbc (nb.trans nc.symm)

/-- Four ordered horizontal hits fail the positive source-area test. -/
theorem horizontal {a b c d : ℝ × ℝ} {s t : ℝ}
    (ha : a.1^2 + a.2^2 = 1) (hb : b.1^2 + b.2^2 = 1)
    (hc : c.1^2 + c.2^2 = 1) (hd : d.1^2 + d.2^2 = 1)
    (had : a ≠ d) (hbc : b ≠ c)
    (hzab : Z a.1 a.2 = Z b.1 b.2) (hzac : Z a.1 a.2 = Z c.1 c.2)
    (hzad : Z a.1 a.2 = Z d.1 d.2)
    (hs : 0 < s) (hst : s < t) (ht : t < 1)
    (hxb : X b.1 = (1-s)*X a.1 + s*X d.1)
    (hyb : Y b.1 b.2 = (1-s)*Y a.1 a.2 + s*Y d.1 d.2)
    (hxc : X c.1 = (1-t)*X a.1 + t*X d.1)
    (hyc : Y c.1 c.2 = (1-t)*Y a.1 a.2 + t*Y d.1 d.2) :
    area a d b * area a d c ≤ 0 := by
  by_cases hab : a = b
  · simp [hab,area]
  by_cases hac : a = c
  · simp [hac,area]
  by_cases hdb : d = b
  · simp [hdb,area,mul_comm]
  by_cases hdc : d = c
  · simp [hdc,area,mul_comm]
  have sb := radius_convex hs (hst.trans ht) hxb hyb
  have sc := radius_convex (hs.trans hst) ht hxc hyc
  have he : radiusSq a = radiusSq d := by
    rcases lt_trichotomy (radiusSq a) (radiusSq d) with l | e | g
    · have lb := mul_pos (sub_pos.mpr (hst.trans ht)) (sub_pos.mpr l)
      have lc := mul_pos (sub_pos.mpr ht) (sub_pos.mpr l)
      exact (no_three_smaller ha hb hc hd hab hac hbc hzab hzac hzad l
        (by linarith only [sb,lb]) (by linarith only [sc,lc])).elim
    · exact e
    · have lb := mul_pos hs (sub_pos.mpr g)
      have lc := mul_pos (hs.trans hst) (sub_pos.mpr g)
      exact (no_three_smaller hd hb hc ha hdb hdc hbc (hzad.symm.trans hzab)
        (hzad.symm.trans hzac) hzad.symm g (by linarith only [sb,lb])
        (by linarith only [sc,lc])).elim
  rw [radius_formula ha, radius_formula hd] at he
  have es := (sq_eq_sq₀ (by positivity : 0 ≤ 1 + 2*a.1^2)
    (by positivity : 0 ≤ 1 + 2*d.1^2)).mp he
  have nd := antipodes ha hd had hzad (by linarith only [es])
  have eb := (two_classes ha hb hzab).resolve_left
    (fun e => hdb (nd.trans (antipodes ha hb hab hzab e).symm))
  have ec := (two_classes ha hc hzac).resolve_left
    (fun e => hdc (nd.trans (antipodes ha hc hac hzac e).symm))
  have nc := antipodes hb hc hbc (hzab.symm.trans hzac) (by linarith only [eb,ec])
  have harea : area a d c = -area a d b := by
    rw [nc,nd]
    unfold area
    dsimp
    ring
  rw [harea,mul_neg,← sq]
  exact neg_nonpos.mpr (sq_nonneg _)

end
end Quadrisecants.Horizontal
