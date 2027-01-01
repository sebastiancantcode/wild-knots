import Quadrisecants.MiddleTurn
import Quadrisecants.ShearedTurn
import Quadrisecants.SelectStrip
import Quadrisecants.JumpSupport

/-! A fixed component of the projected coincidence set carries
nonzero winding in arbitrarily thin sheared rectangles. -/

namespace Quadrisecants.Face.Crossing

open Set Angular Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ} (c : Crossing γ B)

theorem thin_turn {l r : ℝ} (al : c.a ≤ l) (lr : l ≤ r) (rb : r ≤ c.b)
    (hl : l ∈ c.clearColumns) (hr : r ∈ c.clearColumns)
    (ne : turn c.directions l r c.u c.v ≠ 0)
    {g : ℝ → ℝ} (cg : Continuous g)
    (hg : ∀ z ∈ zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v), g z.1 = z.2)
    {t : ℝ} (ht : 0 < t) (h : ∀ x ∈ Icc l r, c.u ≤ g x - t ∧ g x + t ≤ c.v) :
    ∃ n : ℤ, n ≠ 0 ∧ turn (fun x y => c.directions x (g x + y)) l r (-t) t =
      n * (2 * Real.pi) := by
  have sub : Icc l r ⊆ Icc c.a c.b := Icc_subset_Icc al rb
  have ml := left_mem_Icc.mpr lr
  have mr := right_mem_Icc.mpr lr
  have el : Edge (c.directions l) c.u c.v := c.vertical (sub ml) hl
  have er : Edge (c.directions r) c.u c.v := c.vertical (sub mr) hr
  have eb : Edge (fun x => c.directions x c.u) c.a c.b := c.edges.1
  have et : Edge (fun x => c.directions x c.v) c.a c.b := c.edges.2.1
  obtain ⟨⟨n,hn⟩,_⟩ := integral_turn (P := c.directions) lr c.uv.le
    (eb.restrict sub) (et.restrict sub) el er
  have tg : -t ≤ t := (neg_nonpos.mpr ht.le).trans ht.le
  have e := c.middle_turn al lr rb hl hr
    (g := fun x => g x + -t) (h := fun x => g x + t)
    (cg.add continuous_const) (cg.add continuous_const)
    (fun x hx => by simpa only [sub_eq_add_neg] using (h x hx).1)
    (fun _ _ => add_le_add le_rfl tg) (fun x hx => (h x hx).2)
    (fun z hz _ => by rw [hg z hz]; exact ⟨add_lt_of_neg_right _ (neg_lt_zero.mpr ht),
      lt_add_of_pos_right _ ht⟩)
  have s (x) (hx : x ∈ Icc l r) : Icc (g x + -t) (g x + t) ⊆ Icc c.u c.v := by
    rw [← sub_eq_add_neg]
    exact Icc_subset_Icc (h x hx).1 (h x hx).2
  rw [bandTurn_translate g tg (el.restrict (s l ml)) (er.restrict (s r mr))] at e
  exact ⟨n,fun he => ne (by rw [hn,he,Int.cast_zero,zero_mul]),e.symm.trans hn⟩

theorem local_winding (hm : marked (γ '' Icc (-B) B) = ∅) :
    let Z := zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let A := orderedZeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let N := Prod.swap '' orderedZeros γ (γ 0) (Icc c.u c.v) (Icc c.a c.b)
    ∃ s d, c.a < s ∧ s ≤ d ∧ d < c.b ∧ (∀ z ∈ Icc s d, z ∉ c.clearColumns) ∧
    ∀ W : Set Boxes.Plane, IsOpen W → Z ⊆ W → ∀ ε : ℝ, 0 < ε →
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ z ∈ Z, g z.1 = z.2) ∧
      ∃ l ∈ c.clearColumns, ∃ r ∈ c.clearColumns, s - ε < l ∧ l < s ∧ d < r ∧ r < d + ε ∧
        ∃ t > (0 : ℝ), t < ε ∧
          (∀ y ∈ Icc l r, ∀ z ∈ Icc (g y - t) (g y + t),
            (y,z) ∈ W ∩ (Ioo c.a c.b ×ˢ Ioo c.u c.v)) ∧
          (∃ n : ℤ, n ≠ 0 ∧ turn (fun x y => c.directions x (g x + y)) l r (-t) t =
            n * (2 * Real.pi)) ∧
          ((∀ z ∈ Z, z.1 ∈ Icc l r → z ∈ A) ∨ (∀ z ∈ Z, z.1 ∈ Icc l r → z ∈ N)) := by
  intro Z A N
  obtain ⟨s,d,as',sd,db,gap,jump⟩ :=
    jump_support c.clear_open c.clear_edges.1 c.clear_edges.2 c.ab c.accumulated c.jump
      (fun _ _ _ _ => c.constant_on_strip)
  refine ⟨s,d,as',sd,db,gap,?_⟩
  intro W hW hw ε he
  obtain ⟨g,cg,hg,cover⟩ := c.intervals hm hW hw he
  obtain ⟨p,_,q,hq,_,ps,sq,_,t,ht,te,hs,order⟩ :=
    cover s (not_not.mp (gap s (left_mem_Icc.mpr sd)))
  have dq : d < q := lt_of_not_ge fun h => gap q ⟨sq.le,h⟩ hq
  obtain ⟨l,hl,r,hr,al,pl,ls,dr,rq,rb,diff⟩ := jump (max p (s-ε)) (min q (d+ε))
    (max_lt ps (sub_lt_self s he)) (lt_min dq (lt_add_of_pos_right d he))
  have lr := (ls.trans_le sd).trans dr
  have sub := Icc_subset_Icc (max_lt_iff.mp pl).1.le (lt_min_iff.mp rq).1.le
  have ne : turn c.directions l r c.u c.v ≠ 0 := by
    intro e
    exact diff (by rw [c.strip al lr.le rb,e,add_zero])
  refine ⟨g,cg,hg,l,hl,r,hr,(max_lt_iff.mp pl).2,ls,dr,(lt_min_iff.mp rq).2,t,ht,te,
    fun y hy => hs y (sub hy),c.thin_turn al lr.le rb hl hr ne cg hg ht ?_,
    order.imp (fun f z e hz => f z e (sub hz)) (fun f z e hz => f z e (sub hz))⟩
  intro x hx
  have ht' : g x - t ≤ g x + t := by linarith
  exact ⟨(hs x (sub hx) _ (left_mem_Icc.mpr ht')).2.2.1.le,
    (hs x (sub hx) _ (right_mem_Icc.mpr ht')).2.2.2.le⟩

end Quadrisecants.Face.Crossing

