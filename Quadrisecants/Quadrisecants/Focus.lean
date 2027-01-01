import Quadrisecants.LocalWinding
import Quadrisecants.GraphTube

/-! Fixing the graph and the component before choosing a neighborhood. -/

namespace Quadrisecants.Face.Crossing
open Set Angular Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ} (c : Crossing γ B)

/-- Every neighborhood of one fixed connected set of coincidences contains a
sheared rectangle with nonzero winding. Its two vertical edges miss all
coincidences, and every coincidence in it has the same radial order. -/
theorem focus (hm : marked (γ '' Icc (-B) B) = ∅) :
    let Z := zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let A := orderedZeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let N := Prod.swap '' orderedZeros γ (γ 0) (Icc c.u c.v) (Icc c.a c.b)
    ∃ (g : ℝ → ℝ), Continuous g ∧ (∀ z ∈ Z, g z.1 = z.2) ∧
    ∃ s d, c.a < s ∧ s ≤ d ∧ d < c.b ∧ (∀ x ∈ Icc s d, (x,g x) ∈ Z) ∧
    ∀ W : Set Boxes.Plane, IsOpen W → (∀ x ∈ Icc s d, (x,g x) ∈ W) →
    ∀ ε : ℝ, 0 < ε →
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
  obtain ⟨g,cg,hg,cover⟩ := c.intervals hm isOpen_univ (subset_univ _) zero_lt_one
  obtain ⟨p,_,q,hq,_,ps,sq,_,_,_,_,_,order⟩ :=
    cover s (not_not.mp (gap s (left_mem_Icc.mpr sd)))
  have dq : d < q := lt_of_not_ge fun h => gap q ⟨sq.le,h⟩ hq
  have allZ (x) (hx : x ∈ Icc s d) : (x,g x) ∈ Z := by
    obtain ⟨z,hz,rfl⟩ : x ∈ Prod.fst '' Z := not_not.mp (gap x hx)
    rw [hg z hz]
    exact hz
  refine ⟨g,cg,hg,s,d,as',sd,db,allZ,?_⟩
  intro W hW hw ε he
  obtain ⟨δ,hδ,tube⟩ := graph_tube cg sd (hW.inter (isOpen_Ioo.prod isOpen_Ioo))
    (fun x hx => ⟨hw x hx,c.data.inside (allZ x hx)⟩)
  let t := min δ (ε / 2)
  have ht : 0 < t := lt_min hδ (half_pos he)
  have te : t < ε := (min_le_right _ _).trans_lt (half_lt_self he)
  have td : t ≤ δ := min_le_left _ _
  obtain ⟨l,hl,r,hr,al,pl,ls,dr,rq,rb,diff⟩ := jump (max p (s-t)) (min q (d+t))
    (max_lt ps (sub_lt_self s ht)) (lt_min dq (lt_add_of_pos_right d ht))
  obtain ⟨pl',sl⟩ := max_lt_iff.mp pl
  obtain ⟨rq',rd⟩ := lt_min_iff.mp rq
  have lr := (ls.trans_le sd).trans dr
  have ne : turn c.directions l r c.u c.v ≠ 0 := by
    intro e
    exact diff (by rw [c.strip al lr.le rb,e,add_zero])
  have sub := Icc_subset_Icc pl'.le rq'.le
  have hs (y) (hy : y ∈ Icc l r) (z) (hz : z ∈ Icc (g y - t) (g y + t)) :=
    tube y ⟨by linarith [hy.1], by linarith [hy.2]⟩ z
      ⟨by linarith [hz.1], by linarith [hz.2]⟩
  refine ⟨l,hl,r,hr,by linarith,ls,dr,by linarith,t,ht,te,hs,
    c.thin_turn al lr.le rb hl hr ne cg hg ht ?_,
    order.imp (fun f z e hz => f z e (sub hz)) (fun f z e hz => f z e (sub hz))⟩
  intro x hx
  have ht' : g x - t ≤ g x + t := by linarith
  exact ⟨(hs x hx _ (left_mem_Icc.mpr ht')).2.2.1.le,
    (hs x hx _ (right_mem_Icc.mpr ht')).2.2.2.le⟩

end Quadrisecants.Face.Crossing

