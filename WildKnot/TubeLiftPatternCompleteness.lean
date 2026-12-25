module

public import WildKnot.TubeLiftPatternCrossings

@[expose] public section

/-!
# Completeness of the crossing list

The certificate on pairs of translated edges classifies every possible
coincidence of the annular projection. Each listed pair meets at its
prescribed parameters, with strict height inequality. All other coincidences
are repeated copies of the same parameter or a common corner.
-/

open unitInterval
namespace WildKnot.Clasp.Diagram
open Miter Pattern
noncomputable section

def meet (i j : Index) (k : ℤ) (t u : I) : Prop :=
  eval i t Vertex.x = eval j u Vertex.x + 100*(k : ℝ) ∧
  eval i t Vertex.y = eval j u Vertex.y

theorem meet.symm {i j : Index} {k : ℤ} {t u : I} (h : meet i j k t u) :
    meet j i (-k) u t := by
  exact ⟨by rw [Int.cast_neg]; linarith [h.1],h.2.symm⟩

theorem eval_x (i : Index) (t : I) :
    eval i t Vertex.x = (segment i).s.x + t.val * (dx i : ℝ) := by
  simp only [eval, dx, blend, Int.cast_sub]
  ring

theorem eval_y (i : Index) (t : I) :
    eval i t Vertex.y = (segment i).s.y + t.val * (dy i : ℝ) := by
  simp only [eval, dy, blend, Int.cast_sub]
  ring

theorem diff_x (i : Index) (t u : I) :
    eval i t Vertex.x - eval i u Vertex.x = (t.val - u.val) * (dx i : ℝ) := by
  rw [eval_x,eval_x]
  ring

theorem diff_y (i : Index) (t u : I) :
    eval i t Vertex.y - eval i u Vertex.y = (t.val - u.val) * (dy i : ℝ) := by
  rw [eval_y,eval_y]
  ring

variable {i j : Index} {k : ℤ} {t u a b : I}

theorem meet.unique (h : meet i j k t u) (h' : meet i j k a b)
    (hd : det i j ≠ 0) : t = a ∧ u = b := by
  have hn : (dx i : ℝ)*dy j - (dy i : ℝ)*dx j ≠ 0 := by
    exact_mod_cast hd
  have h₁ : (t.val-a.val)*(dx i : ℝ) = (u.val-b.val)*(dx j : ℝ) := by
    rw [← diff_x,← diff_x]; linarith [h.1,h'.1]
  have h₂ : (t.val-a.val)*(dy i : ℝ) = (u.val-b.val)*(dy j : ℝ) := by
    rw [← diff_y,← diff_y,h.2,h'.2]
  constructor
  · apply Subtype.ext
    apply mul_right_cancel₀ hn
    linear_combination (dy j : ℝ)*h₁ - (dx j : ℝ)*h₂
  · apply Subtype.ext
    apply mul_right_cancel₀ hn
    linear_combination (dy i : ℝ)*h₁ - (dx i : ℝ)*h₂

theorem meet.same (h : meet i i 0 t u) : t = u := by
  apply Subtype.ext
  rcases (check_bounds i).2.2 with hd | hd
  · apply mul_right_cancel₀ (Int.cast_ne_zero.mpr hd : (dx i : ℝ) ≠ 0)
    have hx := h.1
    rw [eval_x,eval_x] at hx
    push_cast at hx
    linarith
  · apply mul_right_cancel₀ (Int.cast_ne_zero.mpr hd : (dy i : ℝ) ≠ 0)
    have hy := h.2
    rw [eval_y,eval_y] at hy
    linarith

theorem eval_bounds (i : Index) (t : I) (L : Vertex → ℤ) :
    (min (L (segment i).s) (L (segment i).t) : ℤ) ≤ eval i t L ∧
      eval i t L ≤ (max (L (segment i).s) (L (segment i).t) : ℤ) := by
  rw [Int.cast_min,Int.cast_max]
  exact blend_bound t ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩

theorem x_bounds (i : Index) (t : I) :
    -110 ≤ eval i t Vertex.x ∧ eval i t Vertex.x ≤ 70 := by
  obtain ⟨h,h',_⟩ := check_bounds i
  obtain ⟨a,b⟩ := eval_bounds i t Vertex.x
  exact ⟨le_trans (by exact_mod_cast h) a,le_trans b (by exact_mod_cast h')⟩

theorem meet.tested (h : meet i j k t u) : test i j k := by
  have a : -2 < k := by
    have : (-2:ℝ) < k := by linarith [h.1,x_bounds i t,x_bounds j u]
    exact_mod_cast this
  have b : k < 2 := by
    have : (k:ℝ) < 2 := by linarith [h.1,x_bounds i t,x_bounds j u]
    exact_mod_cast this
  let l : Fin 3 := ⟨(k+1).toNat,by omega⟩
  have e : (l.val:ℤ)-1 = k := by unfold l; simp only; omega
  exact e ▸ check_pairs i j l

theorem meet.not_apart (h : meet i j k t u) : ¬apart i j k := by
  obtain ⟨a,b⟩ := eval_bounds i t Vertex.x
  obtain ⟨c,d⟩ := eval_bounds j u Vertex.x
  obtain ⟨e,f⟩ := eval_bounds i t Vertex.y
  obtain ⟨g,l⟩ := eval_bounds j u Vertex.y
  rintro (h₁ | h₁ | h₁ | h₁)
  · have hf : ((max (segment i).s.x (segment i).t.x : ℤ) : ℝ) <
        (min (segment j).s.x (segment j).t.x : ℤ) + 100*(k:ℝ) := by exact_mod_cast h₁
    linarith [h.1]
  · have hf : ((max (segment j).s.x (segment j).t.x : ℤ) : ℝ) + 100*(k:ℝ) <
        (min (segment i).s.x (segment i).t.x : ℤ) := by exact_mod_cast h₁
    linarith [h.1]
  · have hf : ((max (segment i).s.y (segment i).t.y : ℤ) : ℝ) <
        (min (segment j).s.y (segment j).t.y : ℤ) := by exact_mod_cast h₁
    linarith [h.2]
  · have hf : ((max (segment j).s.y (segment j).t.y : ℤ) : ℝ) <
        (min (segment i).s.y (segment i).t.y : ℤ) := by exact_mod_cast h₁
    linarith [h.2]

theorem corner_criterion {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (he : (t.val - 1)*a = u.val*b) : t = 1 ∧ u = 0 := by
  have ha' := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr t.2.2) ha.le
  have hb' := mul_nonneg u.2.1 hb.le
  have h₀ : (t.val-1)*a = 0 := le_antisymm ha' (he ▸ hb')
  have h₁ : u.val*b = 0 := he ▸ h₀
  exact ⟨Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right ha.ne')),
    Subtype.ext ((mul_eq_zero.mp h₁).resolve_right hb.ne')⟩

theorem meet.corner_end (h : meet i j k t u) (hc : corner i j k) : t = 1 ∧ u = 0 := by
  have hx : eval i 1 Vertex.x = eval j 0 Vertex.x + 100*(k:ℝ) := by
    simp [eval,blend,hc.1,moved]
  have hy : eval i 1 Vertex.y = eval j 0 Vertex.y := by
    simp [eval,blend,hc.1,moved]
  have h₁ : (t.val-1)*(dx i : ℝ) = u.val*(dx j : ℝ) := by
    have e : eval i t Vertex.x - eval i 1 Vertex.x = eval j u Vertex.x - eval j 0 Vertex.x := by
      linarith [h.1]
    simpa only [diff_x,Set.Icc.coe_one,Set.Icc.coe_zero,sub_zero] using e
  have h₂ : (t.val-1)*(dy i : ℝ) = u.val*(dy j : ℝ) := by
    have e : eval i t Vertex.y - eval i 1 Vertex.y = eval j u Vertex.y - eval j 0 Vertex.y := by
      rw [h.2,hy]
    simpa only [diff_y,Set.Icc.coe_one,Set.Icc.coe_zero,sub_zero] using e
  rcases hc.2 with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · exact corner_criterion (a := (dx i : ℝ)+dy i) (b := (dx j : ℝ)+dy j)
      (by exact_mod_cast a) (by exact_mod_cast b) (by rw [mul_add,mul_add,h₁,h₂])
  · exact corner_criterion (a := -((dx i : ℝ)+dy i)) (b := -((dx j : ℝ)+dy j))
      (neg_pos.mpr (by exact_mod_cast a)) (neg_pos.mpr (by exact_mod_cast b))
      (by rw [mul_neg,mul_neg,mul_add,mul_add,h₁,h₂])
  · exact corner_criterion (a := (dx i : ℝ)-dy i) (b := (dx j : ℝ)-dy j)
      (by exact_mod_cast a) (by exact_mod_cast b) (by rw [mul_sub,mul_sub,h₁,h₂])
  · exact corner_criterion (a := -((dx i : ℝ)-dy i)) (b := -((dx j : ℝ)-dy j))
      (neg_pos.mpr (by exact_mod_cast a)) (neg_pos.mpr (by exact_mod_cast b))
      (by rw [mul_neg,mul_neg,mul_sub,mul_sub,h₁,h₂])


def Mark.parameter (m : Mark) (h : m.n < 36) : I :=
  ⟨m.n / (36:ℝ), by positivity, by
    have h' : (m.n:ℝ) < 36 := by exact_mod_cast h
    linarith⟩

theorem Mark.eq (m : Mark) (h : m.n < 36) (L : Vertex → ℤ) :
    eval m.i (m.parameter h) L = m.val L / (36:ℝ) := by
  simp only [Mark.parameter,Mark.val,eval,blend]
  push_cast
  ring

def low (a : Arc) := (event a).below.parameter (check_event a).2.1
def high (a : Arc) := (event a).above.parameter (check_event a).2.2.2.1

theorem within (a : Arc) :
    0 < (low a).val ∧ (low a).val < 1 ∧ 0 < (high a).val ∧ (high a).val < 1 := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := check_event a
  have a₁ : 0 < ((event a).below.n:ℝ) := by exact_mod_cast h₁
  have a₂ : ((event a).below.n:ℝ) < 36 := by exact_mod_cast h₂
  have a₃ : 0 < ((event a).above.n:ℝ) := by exact_mod_cast h₃
  have a₄ : ((event a).above.n:ℝ) < 36 := by exact_mod_cast h₄
  simp only [low,high,Mark.parameter]
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem event_meets (a : Arc) :
    meet (event a).below.i (event a).above.i (event a).shift (low a) (high a) := by
  obtain ⟨_,_,_,_,hx,hy,_⟩ := check_event a
  unfold meet low high
  rw [Mark.eq,Mark.eq,Mark.eq,Mark.eq,hx,hy]
  push_cast
  exact ⟨by ring,rfl⟩

theorem height (a : Arc) :
    eval (event a).below.i (low a) Vertex.z < eval (event a).above.i (high a) Vertex.z := by
  obtain ⟨_,_,_,_,_,_,hz,_⟩ := check_event a
  unfold low high
  rw [Mark.eq,Mark.eq]
  exact div_lt_div_of_pos_right (by exact_mod_cast hz) (by norm_num)

theorem event_det (a : Arc) :
    det (event a).below.i (event a).above.i ≠ 0 :=
  (check_event a).2.2.2.2.2.2.2

def recorded (i j : Index) (k : ℤ) (t u : I) : Prop :=
  ∃ a : Arc, i = (event a).below.i ∧ j = (event a).above.i ∧
    k = (event a).shift ∧ t = low a ∧ u = high a

theorem meet.record (h : meet i j k t u) (hl : listed i j k) : recorded i j k t u := by
  obtain ⟨c,rfl,rfl,rfl⟩ := hl
  exact ⟨c,rfl,rfl,rfl,h.unique (event_meets c) (event_det c)⟩

theorem recorded.height_lt (h : recorded i j k t u) :
    eval i t Vertex.z < eval j u Vertex.z := by
  obtain ⟨c,rfl,rfl,_,rfl,rfl⟩ := h
  exact height c

theorem corner_eq (hc : corner i j k) : eval i 1 Vertex.z = eval j 0 Vertex.z := by
  simp [eval,blend,hc.1,moved]

/-- Any genuine undercrossing has one of the listed pairs of segment parameters.
The statement includes possible endpoints in its domain and eliminates them. -/
theorem meet.under (h : meet i j k t u) (hz : eval i t Vertex.z < eval j u Vertex.z) :
    recorded i j k t u := by
  rcases h.tested with he | ⟨rfl,rfl⟩ | hc | hc | hl | hl
  · exact (h.not_apart he).elim
  · exact (hz.ne (congrArg (fun s => eval i s Vertex.z) h.same)).elim
  · obtain ⟨rfl,rfl⟩ := h.corner_end hc
    exact (hz.ne (corner_eq hc)).elim
  · obtain ⟨rfl,rfl⟩ := h.symm.corner_end hc
    exact (hz.ne (corner_eq hc).symm).elim
  · exact h.record hl
  · exact (hz.not_ge (h.symm.record hl).height_lt.le).elim

/-- The annular projection uses the angle modulo one turn and the radial
coordinate. The following statement recovers all nine over/under encounters. -/
def annular_under (i j : Index) (t u : I) : Prop :=
  (((point i t).x / 100 : ℝ) : Angle) = (((point j u).x / 100 : ℝ) : Angle) ∧
  (point i t).y = (point j u).y ∧ (point i t).z < (point j u).z

theorem classification : annular_under i j t u ↔
    ∃ a : Arc, i = (event a).below.i ∧ j = (event a).above.i ∧ t = low a ∧ u = high a := by
  simp only [annular_under,point_eval,angle_eq]
  constructor
  · rintro ⟨⟨k,hx⟩,hy,hz⟩
    have h : meet i j k t u := ⟨by linarith,hy⟩
    obtain ⟨a,hi,hj,_,ht,hu⟩ := h.under hz
    exact ⟨a,hi,hj,ht,hu⟩
  · rintro ⟨a,rfl,rfl,rfl,rfl⟩
    obtain ⟨hx,hy⟩ := event_meets a
    exact ⟨⟨(event a).shift,by linarith⟩,hy,height a⟩

/-- Every actual annular undercrossing yields a signed relator of Fox's list.
Conversely every relator occurs, by classification at its two marked parameters. -/
theorem every_crossing (h : annular_under i j t u) :
    ∃ a : Arc, i = (event a).below.i ∧ j = (event a).above.i ∧ t = low a ∧ u = high a ∧
      (event a).word = Fox.relator a := by
  obtain ⟨a,hi,hj,ht,hu⟩ := classification.mp h
  exact ⟨a,hi,hj,ht,hu,(read_event a).2.2.2.2⟩

theorem every_relator (a : Arc) :
    annular_under (event a).below.i (event a).above.i (low a) (high a) ∧
    (event a).word = Fox.relator a :=
  ⟨classification.mpr ⟨a,rfl,rfl,rfl,rfl⟩, (read_event a).2.2.2.2⟩

end
end WildKnot.Clasp.Diagram
