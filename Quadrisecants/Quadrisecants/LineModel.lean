import Quadrisecants.Witness

/-!
# Lines meeting the polynomial parametrization of the torus trefoil

We represent affine lines by their point sets. A nonhorizontal line is
oriented by increasing height. A horizontal line uses the two outer hits
as affine coordinates. These are the two cases of the height projection
of a line. Positions on the source circle are tested by signed triangle
areas, avoiding angle coordinates and branch cuts.
-/
namespace Quadrisecants.LineModel
open Quadrisecants.Witness

noncomputable section

abbrev Param := ℝ × ℝ
abbrev Space := ℝ × ℝ × ℝ
abbrev Line := Set Space
def x (a : Param) := X a.1
def y (a : Param) := Y a.1 a.2
def z (a : Param) := Z a.1 a.2
def unit (a : Param) : Prop := a.1^2 + a.2^2 = 1
def curve (a : Param) : Space := (x a, y a, z a)

def area (a d b : Param) :=
  (d.1-a.1)*(b.2-a.2) - (d.2-a.2)*(b.1-a.1)

/-- For four distinct points on a circle, the chord ab separates c
and d precisely in cyclic order acbd up to reversal. In that order
b and c are on the same side of ad. We include both sign tests. -/
def alternates (a b c d : Param) : Prop :=
  area a b c * area a b d < 0 ∧ 0 < area a d b * area a d c

def graph (u v w r : ℝ) : Line :=
  {p | p.1 = u+v*p.2.2 ∧ p.2.1 = w+r*p.2.2}

def through (a d : Param) : Line :=
  {p | ∃ k : ℝ, p = ((1-k)*x a+k*x d, (1-k)*y a+k*y d, (1-k)*z a+k*z d)}

def rising (u v w r : ℝ) : Prop :=
  ∃ a b c d : Param, unit a ∧ unit b ∧ unit c ∧ unit d ∧
    z a < z b ∧ z b < z c ∧ z c < z d ∧ alternates a b c d ∧
    curve a ∈ graph u v w r ∧ curve b ∈ graph u v w r ∧
    curve c ∈ graph u v w r ∧ curve d ∈ graph u v w r

def level (L : Line) : Prop :=
  ∃ (a b c d : Param) (s t : ℝ), unit a ∧ unit b ∧ unit c ∧ unit d ∧
    a ≠ d ∧ b ≠ c ∧ curve a ≠ curve d ∧
    z a = z b ∧ z a = z c ∧ z a = z d ∧ 0 < s ∧ s < t ∧ t < 1 ∧
    x b = (1-s)*x a+s*x d ∧ y b = (1-s)*y a+s*y d ∧
    x c = (1-t)*x a+t*x d ∧ y c = (1-t)*y a+t*y d ∧
    alternates a b c d ∧ L = through a d

def alternatingLine (L : Line) : Prop :=
  (∃ u v w r : ℝ, rising u v w r ∧ L = graph u v w r) ∨ level L

lemma neg_unit {a : Param} (ha : unit a) : unit (-a) := by
  change (-a.1)^2 + (-a.2)^2 = 1
  rw [neg_sq, neg_sq]
  exact ha

lemma neg_z (a : Param) : z (-a) = z a := by
  change 2*(-a.1)*(-a.2) = 2*a.1*a.2
  ring

lemma neg_area (a b c : Param) : area (-a) (-b) (-c) = area a b c := by
  simp only [area, Prod.fst_neg, Prod.snd_neg]
  ring

lemma neg_hit {a : Param} {u v w r : ℝ} (ha : curve a ∈ graph u v w r) :
    curve (-a) ∈ graph (-u) (-v) (-w) (-r) := by
  change x a = u+v*z a ∧ y a = w+r*z a at ha
  change x (-a) = -u + -v*z (-a) ∧ y (-a) = -w + -r*z (-a)
  have hx : x (-a) = -x a := by
    simp only [x, X, Prod.fst_neg]
    ring
  have hy : y (-a) = -y a := by
    simp only [y, Y, Prod.fst_neg, Prod.snd_neg]
    ring
  rw [hx, hy, neg_z, ha.1, ha.2]
  constructor <;> ring

theorem rotate {u v w r : ℝ} (h : rising u v w r) : rising (-u) (-v) (-w) (-r) := by
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hbc,hcd,halt,h1,h2,h3,h4⟩ := h
  refine ⟨-a,-b,-c,-d,neg_unit ha,neg_unit hb,neg_unit hc,neg_unit hd,
    ?_,?_,?_,?_,neg_hit h1,neg_hit h2,neg_hit h3,neg_hit h4⟩
  · simpa only [neg_z] using hab
  · simpa only [neg_z] using hbc
  · simpa only [neg_z] using hcd
  · simpa only [alternates,neg_area] using halt

/-- One positive-intercept line has four distinct hits in alternating order. -/
theorem positive_example : ∃ C M : ℝ, 0 < C ∧ rising C 0 0 M := by
  obtain ⟨q,r,t,s,m,C,qp,_,_,rn,tp,sp,hq,hr,cp,hxq,hxr,hyq,hyr,hyrs,hyqt,
          _,hn,hp,_,hh⟩ := alternating_witness
  have h1 : Z q (-t) = -Z q t := by unfold Z; ring
  have h2 : Z r s = -Z r (-s) := by unfold Z; ring
  have h3 : r-q < 0 := by linarith
  refine ⟨C,m/2,cp,(q,-t),(r,s),(r,-s),(q,t),?_,hr,?_,hq,?_,lt_trans hn hp,hh,?_,?_,?_,?_,?_⟩
  · change q^2 + (-t)^2 = 1
    rw [neg_sq]; exact hq
  · change r^2 + (-s)^2 = 1
    rw [neg_sq]; exact hr
  · change Z q (-t) < Z r s
    rw [h1,h2]
    linarith
  · have n : (r-q)*(2*t) < 0 := mul_neg_of_neg_of_pos h3 (by positivity)
    have p : 0 < -(r-q)*(2*s) := mul_pos (neg_pos.mpr h3) (by positivity)
    have p' : 0 < -(r-q)*(2*t) := mul_pos (neg_pos.mpr h3) (by positivity)
    simp only [alternates,area]
    constructor
    · convert mul_neg_of_pos_of_neg p n using 1; ring
    · convert mul_pos p' p' using 1; ring
  · change X q = C+0*Z q (-t) ∧ Y q (-t) = 0+m/2*Z q (-t)
    constructor <;> linarith
  · change X r = C+0*Z r s ∧ Y r s = 0+m/2*Z r s
    constructor <;> linarith
  · change X r = C+0*Z r (-s) ∧ Y r (-s) = 0+m/2*Z r (-s)
    constructor <;> linarith
  · change X q = C+0*Z q t ∧ Y q t = 0+m/2*Z q t
    constructor <;> linarith

theorem distinct_graphs {C : ℝ} (hc : 0 < C) (M : ℝ) :
    graph C 0 0 M ≠ graph (-C) (-0) (-0) (-M) := by
  intro he
  have h : (C,(0:ℝ),(0:ℝ)) ∈ graph C 0 0 M := by simp [graph]
  rw [he] at h
  have h' : C = -C + -0*(0:ℝ) := h.1
  linarith

end
end Quadrisecants.LineModel

