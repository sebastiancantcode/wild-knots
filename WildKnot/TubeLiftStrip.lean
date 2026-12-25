module

public import WildKnot.TubeLift

@[expose] public section

/-!
# Thickening a rectangular diagram

At a corner we choose a transverse vector (a,b) along the miter line.
On an edge we interpolate the endpoints of the two miters at the same
transverse parameter. The vertical coordinate is independent of the miter.
All tests below involve integers alone.
-/

open unitInterval

namespace WildKnot.Miter
open Standard
noncomputable section

structure Point where
  x : ℝ
  y : ℝ
  z : ℝ

structure Vertex where
  x : ℤ
  y : ℤ
  z : ℤ
  a : ℤ
  b : ℤ
  deriving DecidableEq

structure Edge where
  s : Vertex
  t : Vertex
  deriving DecidableEq

def blend (t : I) (a b : ℝ) : ℝ := (1 - t.val) * a + t.val * b

def interp (t : I) (p q : Point) : Point :=
  ⟨blend t p.x q.x, blend t p.y q.y, blend t p.z q.z⟩

theorem re_le (p : Disk) : |p.val.re| ≤ 1 := (Complex.abs_re_le_norm _).trans (norm_le p)
theorem im_le (p : Disk) : |p.val.im| ≤ 1 := (Complex.abs_im_le_norm _).trans (norm_le p)

namespace Vertex

def atDisk (v : Vertex) (p : Disk) : Point :=
  ⟨v.x + v.a * p.val.re, v.y + v.b * p.val.re, v.z + p.val.im⟩

def proj (v : Vertex) (p : Point) : ℝ := v.b * p.x - v.a * p.y

def pr (v w : Vertex) : ℤ := v.b * w.x - v.a * w.y

def det (v w : Vertex) : ℤ := v.b * w.a - v.a * w.b

def good (v : Vertex) : Prop := |v.a| ≤ 1 ∧ |v.b| ≤ 1 ∧ (v.a ≠ 0 ∨ v.b ≠ 0)

instance (v : Vertex) : Decidable v.good := by unfold good; infer_instance

theorem proj_interp (v : Vertex) (p q : Point) (t : I) :
    v.proj (interp t p q) = blend t (v.proj p) (v.proj q) := by
  simp only [proj,interp,blend]
  ring

theorem proj_atDisk (v w : Vertex) (p : Disk) :
    v.proj (w.atDisk p) = v.pr w + (v.det w : ℝ) * p.val.re := by
  simp only [proj,atDisk,pr,det,Int.cast_sub,Int.cast_mul]
  ring

@[simp] theorem proj_self (v : Vertex) (p : Disk) : v.proj (v.atDisk p) = v.pr v := by
  rw [proj_atDisk, show v.det v = 0 by unfold det; ring]
  simp

theorem injective (v : Vertex) (h : v.good) : Function.Injective v.atDisk := by
  intro p q he
  apply Subtype.ext
  apply Complex.ext
  · rcases h.2.2 with ha | hb
    · have hp : (v.x : ℝ) + v.a * p.val.re = v.x + v.a * q.val.re := congrArg Point.x he
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr ha) (add_left_cancel hp)
    · have hp : (v.y : ℝ) + v.b * p.val.re = v.y + v.b * q.val.re := congrArg Point.y he
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hb) (add_left_cancel hp)
  · have hp : (v.z : ℝ) + p.val.im = v.z + q.val.im := congrArg Point.z he
    exact add_left_cancel hp

theorem transverse (v w : Vertex) (p : Disk) :
    |(v.det w : ℝ) * p.val.re| ≤ (|v.det w| : ℤ) := by
  rw [abs_mul, Int.cast_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (re_le _)

end Vertex

theorem blend_bound (t : I) {x y a b : ℝ}
    (h : a ≤ x ∧ x ≤ b) (h' : a ≤ y ∧ y ≤ b) :
    a ≤ blend t x y ∧ blend t x y ≤ b := by
  have ht : 0 ≤ 1 - t.val := sub_nonneg.mpr t.2.2
  unfold blend
  constructor
  · linarith [mul_le_mul_of_nonneg_left h.1 ht, mul_le_mul_of_nonneg_left h'.1 t.2.1]
  · linarith [mul_le_mul_of_nonneg_left h.2 ht, mul_le_mul_of_nonneg_left h'.2 t.2.1]

theorem blend_eq (t u : I) {x y : ℝ} (hlt : x < y) (he : blend t x y = blend u x y) :
    t = u := by
  apply Subtype.ext
  apply mul_left_cancel₀ (sub_ne_zero.mpr hlt.ne')
  unfold blend at he
  linarith

theorem blend_touch {x y z : ℝ} {t u : I} (h : x < y) (h' : y < z)
    (he : blend t x y = blend u y z) : t = 1 ∧ u = 0 := by
  have a := blend_bound t (x := x) (y := y) ⟨le_rfl,h.le⟩ ⟨h.le,le_rfl⟩
  have b := blend_bound u (x := y) (y := z) ⟨le_rfl,h'.le⟩ ⟨h'.le,le_rfl⟩
  have e : blend t x y = y := le_antisymm a.2 (he.symm ▸ b.1)
  exact ⟨blend_eq _ _ h (by rw [e]; simp [blend]),
    blend_eq _ _ h' (by rw [← he,e]; simp [blend])⟩

namespace Edge

def atDisk (e : Edge) (t : I) (p : Disk) : Point := interp t (e.s.atDisk p) (e.t.atDisk p)

@[simp] theorem at_zero (e : Edge) (p : Disk) : e.atDisk 0 p = e.s.atDisk p := by
  simp [atDisk,interp,blend]

@[simp] theorem at_one (e : Edge) (p : Disk) : e.atDisk 1 p = e.t.atDisk p := by
  simp [atDisk,interp,blend]

def good (e : Edge) : Prop :=
  e.s.good ∧ e.t.good ∧
  ((e.s.x = e.t.x ∧ e.s.a = e.t.a ∧ e.s.a ≠ 0) ∨
   (e.s.y = e.t.y ∧ e.s.b = e.t.b ∧ e.s.b ≠ 0)) ∧
  e.s.pr e.s + |e.s.det e.t| < e.s.pr e.t ∧
  e.t.pr e.s + |e.t.det e.s| < e.t.pr e.t

instance (e : Edge) : Decidable e.good := by unfold good; infer_instance

variable {e d : Edge} {p q : Disk} {t u : I}

theorem ahead (h : e.good) (p : Disk) :
    e.s.proj (e.s.atDisk p) < e.s.proj (e.t.atDisk p) := by
  rw [Vertex.proj_self,Vertex.proj_atDisk]
  have hlt : (e.s.pr e.s : ℝ) + (|e.s.det e.t| : ℤ) < e.s.pr e.t := by exact_mod_cast h.2.2.2.1
  linarith [(abs_le.mp (e.s.transverse e.t p)).1]

theorem behind (h : e.good) (p : Disk) :
    e.t.proj (e.s.atDisk p) < e.t.proj (e.t.atDisk p) := by
  rw [Vertex.proj_self,Vertex.proj_atDisk]
  have hlt : (e.t.pr e.s : ℝ) + (|e.t.det e.s| : ℤ) < e.t.pr e.t := by exact_mod_cast h.2.2.2.2
  linarith [(abs_le.mp (e.t.transverse e.s p)).2]

theorem injective (h : e.good) (he : e.atDisk t p = e.atDisk u q) : t = u ∧ p = q := by
  have hr : p.val.re = q.val.re := by
    rcases h.2.2.1 with ⟨hx,ha,hn⟩ | ⟨hy,hb,hn⟩
    · have e₁ := congrArg Point.x he
      simp only [atDisk,interp,blend,Vertex.atDisk,← hx,← ha] at e₁
      apply mul_left_cancel₀ (show (e.s.a : ℝ) ≠ 0 from Int.cast_ne_zero.mpr hn)
      linarith
    · have e₁ := congrArg Point.y he
      simp only [atDisk,interp,blend,Vertex.atDisk,← hy,← hb] at e₁
      apply mul_left_cancel₀ (show (e.s.b : ℝ) ≠ 0 from Int.cast_ne_zero.mpr hn)
      linarith
  have ht : t = u := by
    have h₁ := congrArg e.s.proj he
    rw [atDisk, atDisk, Vertex.proj_interp, Vertex.proj_interp] at h₁
    apply blend_eq _ _ (ahead h q)
    simpa only [Vertex.proj_atDisk,hr] using h₁
  subst u
  have h₂ := congrArg Point.z he
  simp only [atDisk,interp,blend,Vertex.atDisk] at h₂
  exact ⟨rfl, Subtype.ext (Complex.ext hr (by linarith))⟩

theorem touching (h : e.good) (h' : d.good) (joint : e.t = d.s)
    (he : e.atDisk t p = d.atDisk u q) : t = 1 ∧ u = 0 ∧ p = q := by
  have h₁ := congrArg e.t.proj he
  rw [atDisk, atDisk, Vertex.proj_interp, Vertex.proj_interp] at h₁
  have ha := ahead h' q
  rw [← joint] at h₁ ha
  have hmid : e.t.proj (e.t.atDisk q) = e.t.proj (e.t.atDisk p) := by simp
  rw [hmid] at h₁ ha
  obtain ⟨rfl,rfl⟩ := blend_touch (behind h p) ha h₁
  rw [at_one,at_zero,← joint] at he
  exact ⟨rfl,rfl,e.t.injective h.2.1 he⟩


def lo (e : Edge) (L : Vertex → ℤ) : ℤ := min (L e.s) (L e.t) - 1
def hi (e : Edge) (L : Vertex → ℤ) : ℤ := max (L e.s) (L e.t) + 1

theorem bounds (e : Edge) (L : Vertex → ℤ) (a b : ℝ) (t : I)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    e.lo L ≤ blend t (L e.s + a) (L e.t + b) ∧ blend t (L e.s + a) (L e.t + b) ≤ e.hi L := by
  have hs : (e.lo L : ℝ) ≤ (L e.s : ℝ) - 1 := by
    exact_mod_cast (show e.lo L ≤ L e.s - 1 by unfold lo; omega)
  have ht : (e.lo L : ℝ) ≤ (L e.t : ℝ) - 1 := by
    exact_mod_cast (show e.lo L ≤ L e.t - 1 by unfold lo; omega)
  have hs' : (L e.s : ℝ) + 1 ≤ e.hi L := by
    exact_mod_cast (show L e.s + 1 ≤ e.hi L by unfold hi; omega)
  have ht' : (L e.t : ℝ) + 1 ≤ e.hi L := by
    exact_mod_cast (show L e.t + 1 ≤ e.hi L by unfold hi; omega)
  apply blend_bound
  · constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2]
  · constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2]

theorem x_bounds (h : e.good) (t : I) (p : Disk) :
    e.lo Vertex.x ≤ (e.atDisk t p).x ∧ (e.atDisk t p).x ≤ e.hi Vertex.x := by
  apply bounds
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (re_le _)).trans (by exact_mod_cast h.1.1)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (re_le _)).trans (by exact_mod_cast h.2.1.1)

theorem y_bounds (h : e.good) (t : I) (p : Disk) :
    e.lo Vertex.y ≤ (e.atDisk t p).y ∧ (e.atDisk t p).y ≤ e.hi Vertex.y := by
  apply bounds
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (re_le _)).trans (by exact_mod_cast h.1.2.1)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (re_le _)).trans (by exact_mod_cast h.2.1.2.1)

theorem z_bounds (e : Edge) (t : I) (p : Disk) :
    e.lo Vertex.z ≤ (e.atDisk t p).z ∧ (e.atDisk t p).z ≤ e.hi Vertex.z :=
  bounds _ _ _ _ _ (im_le _) (im_le _)

def gap (e d : Edge) (L : Vertex → ℤ) : Prop := e.hi L < d.lo L ∨ d.hi L < e.lo L
def apart (e d : Edge) : Prop := e.gap d Vertex.x ∨ e.gap d Vertex.y ∨ e.gap d Vertex.z

instance (e d : Edge) : Decidable (e.apart d) := by unfold apart gap; infer_instance

theorem not_gap {L : Vertex → ℤ} {a b : ℝ} (h : e.lo L ≤ a ∧ a ≤ e.hi L)
    (h' : d.lo L ≤ b ∧ b ≤ d.hi L) (he : a = b) : ¬e.gap d L := by
  rintro (hg | hg)
  · have he' : (d.lo L : ℝ) ≤ e.hi L := h'.1.trans (he ▸ h.2)
    exact hg.not_ge (by exact_mod_cast he')
  · have he' : (e.lo L : ℝ) ≤ d.hi L := h.1.trans (he.symm ▸ h'.2)
    exact hg.not_ge (by exact_mod_cast he')

theorem not_apart (h : e.good) (h' : d.good) (he : e.atDisk t p = d.atDisk u q) :
    ¬e.apart d := by
  rintro (hg | hg | hg)
  · exact not_gap (x_bounds h t p) (x_bounds h' u q) (congrArg Point.x he) hg
  · exact not_gap (y_bounds h t p) (y_bounds h' u q) (congrArg Point.y he) hg
  · exact not_gap (z_bounds e t p) (z_bounds d u q) (congrArg Point.z he) hg

end Edge
end
end WildKnot.Miter
