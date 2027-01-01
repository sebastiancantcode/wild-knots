import Quadrisecants.StripTurn
import Quadrisecants.Prefix
import Quadrisecants.CoverProjection

/-! Selecting a strip on which the angular difference makes a nonzero turn. -/

namespace Quadrisecants.Face.Crossing

open Set Angular Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ} (c : Crossing γ B)

theorem select_strip (hm : marked (γ '' Icc (-B) B) = ∅)
    {W : Set Boxes.Plane} (hW : IsOpen W)
    (hZ : zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v) ⊆ W)
    {ε : ℝ} (hε : 0 < ε) :
    let Z := zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let A := orderedZeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let N := Prod.swap '' orderedZeros γ (γ 0) (Icc c.u c.v) (Icc c.a c.b)
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ z ∈ Z, g z.1 = z.2) ∧
      ∃ l ∈ c.clearColumns, ∃ r ∈ c.clearColumns, c.a ≤ l ∧ l < r ∧ r ≤ c.b ∧
        turn c.directions l r c.u c.v ≠ 0 ∧
        ∃ t > (0 : ℝ), t < ε ∧
          (∀ y ∈ Icc l r, ∀ z ∈ Icc (g y - t) (g y + t),
            (y,z) ∈ W ∩ (Ioo c.a c.b ×ˢ Ioo c.u c.v)) ∧
          ((∀ z ∈ Z, z.1 ∈ Icc l r → z ∈ A) ∨ (∀ z ∈ Z, z.1 ∈ Icc l r → z ∈ N)) := by
  intro Z A N
  obtain ⟨g,cg,hg,cover⟩ := c.intervals hm hW hZ hε
  let D := fun l r => ∃ t > (0 : ℝ), t < ε ∧
    (∀ y ∈ Icc l r, ∀ z ∈ Icc (g y - t) (g y + t),
      (y,z) ∈ W ∩ (Ioo c.a c.b ×ˢ Ioo c.u c.v)) ∧
    ((∀ z ∈ Z, z.1 ∈ Icc l r → z ∈ A) ∨ (∀ z ∈ Z, z.1 ∈ Icc l r → z ∈ N))
  have mono : ∀ l r, D l r → ∀ x ∈ Icc l r, D x r := by
    rintro l r ⟨t,ht,te,hW',h⟩ x hx
    have ss : Icc x r ⊆ Icc l r := Icc_subset_Icc_left hx.1
    refine ⟨t,ht,te,fun y hy => hW' y (ss hy),?_⟩
    exact h.imp (fun f z e hz => f z e (ss hz)) (fun f z e hz => f z e (ss hz))
  obtain ⟨l,hl,r,hr,al,lr,rb,hd,ne⟩ :=
    jump_interval c.clear_open c.clear_edges.1 c.clear_edges.2 c.ab c.accumulated c.jump
      (fun _ _ _ _ => c.constant_on_strip) D mono
      (fun x _ hx => cover x (not_not.mp hx))
  refine ⟨g,cg,hg,l,hl,r,hr,al,lr,rb,?_,hd⟩
  intro he
  exact ne (by rw [c.strip al lr.le rb, he, add_zero])

end Quadrisecants.Face.Crossing

