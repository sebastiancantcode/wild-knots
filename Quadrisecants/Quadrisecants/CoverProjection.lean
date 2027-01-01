import Quadrisecants.CrossingCover

/-! Projecting a sheared cover onto the first parameter. -/

namespace Quadrisecants.Face

open Set Angular Local Boxes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ}

/-- Every projected contact lies strictly inside an interval of one radial
order. Its endpoints miss the entire projected zero set, and the full closed
strip along the common graph lies in the prescribed neighborhood inside the open rectangle. -/
theorem Crossing.intervals (c : Crossing γ B) (hm : marked (γ '' Icc (-B) B) = ∅)
    {W : Set Boxes.Plane} (hW : IsOpen W)
    (hZ : zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v) ⊆ W)
    {ε : ℝ} (hε : 0 < ε) :
    let Z := zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let A := orderedZeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
    let N := Prod.swap '' orderedZeros γ (γ 0) (Icc c.u c.v) (Icc c.a c.b)
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ z ∈ Z, g z.1 = z.2) ∧
      ∀ x ∈ Prod.fst '' Z, ∃ l ∉ Prod.fst '' Z, ∃ r ∉ Prod.fst '' Z,
        c.a ≤ l ∧ l < x ∧ x < r ∧ r ≤ c.b ∧
        ∃ t > (0 : ℝ), t < ε ∧
          (∀ y ∈ Icc l r, ∀ z ∈ Icc (g y - t) (g y + t),
            (y,z) ∈ W ∩ (Ioo c.a c.b ×ˢ Ioo c.u c.v)) ∧
          ((∀ z ∈ Z, z.1 ∈ Icc l r → z ∈ A) ∨ (∀ z ∈ Z, z.1 ∈ Icc l r → z ∈ N)) := by
  intro Z A N
  obtain ⟨g,hg,s,t,F,G,hs,ht,hF,hG,_,sf,sg⟩ := c.cover hm hW hZ hε
  let H := Shear.shear g hg
  let U := W ∩ (Ioo c.a c.b ×ˢ Ioo c.u c.v)
  have part : Z = A ∪ N := c.data.partition
  have axis (z : Boxes.Plane) (hz : z ∈ Z) : (H z).2 = 0 := by
    rcases (part ▸ hz : z ∈ A ∪ N) with ha | hn
    · exact hF.axis z ha
    · exact hG.axis z hn
  refine ⟨g,hg,fun z hz => (sub_eq_zero.mp (show z.2 - g z.1 = 0 from axis z hz)).symm,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨K,P,d,p,hK,hC,hd,hp,hwi,sub⟩ :
      ∃ (K P : Set Boxes.Plane) (d : ℝ) (p : Boxes.Plane),
        (K = A ∨ K = N) ∧ BoxCover K Z H d P ∧ d < ε ∧ p ∈ P ∧
        w ∈ interior (box H d p) ∧ box H d p ⊆ U := by
    rcases (part ▸ hw : w ∈ A ∪ N) with ha | hn
    · obtain ⟨p,hp,hpi⟩ := hF.covers _ ha
      exact ⟨A,F,s,p,.inl rfl,hF,hs,hp,hpi,(sf p hp).1⟩
    · obtain ⟨p,hp,hpi⟩ := hG.covers _ hn
      exact ⟨N,G,t,p,.inr rfl,hG,ht,hp,hpi,(sg p hp).1⟩
  have hit (z : Boxes.Plane) (hz : z ∈ Z) (hy : z.1 ∈ Icc p.1 p.2) : z ∈ box H d p := by
    change H z ∈ Icc p.1 p.2 ×ˢ Icc (-d) d
    refine ⟨hy,?_⟩
    rw [axis z hz]
    exact ⟨neg_nonpos.mpr hC.pos.le,hC.pos.le⟩
  have strict : ∀ y ∈ Prod.fst '' Z, y ∈ Icc p.1 p.2 → y ∈ Ioo p.1 p.2 := by
    rintro _ ⟨z,hz,rfl⟩ hy
    have hint : z ∈ interior (box H d p) := by
      by_contra hh
      exact disjoint_left.mp (hC.avoids_frontier hp) hz ⟨subset_closure (hit z hz hy),hh⟩
    rw [interior_box,Rectangles.interior_rect,mem_preimage] at hint
    exact hint.1
  have full (y : ℝ) (hy : y ∈ Icc p.1 p.2) (z : ℝ) (hz : z ∈ Icc (g y - d) (g y + d)) :
      (y,z) ∈ U := by
    apply sub
    change (y,z - g y) ∈ Icc p.1 p.2 ×ˢ Icc (-d) d
    exact ⟨hy,by linarith only [hz.1],by linarith only [hz.2]⟩
  have horiz (y : ℝ) (hy : y ∈ Icc p.1 p.2) : y ∈ Ioo c.a c.b :=
    (full y hy (g y) ⟨sub_le_self _ hC.pos.le,le_add_of_nonneg_right hC.pos.le⟩).2.1
  have hl := left_mem_Icc.mpr (hC.ordered p hp).le
  have hr := right_mem_Icc.mpr (hC.ordered p hp).le
  rw [interior_box,Rectangles.interior_rect,mem_preimage] at hwi
  refine ⟨p.1,fun h => (strict _ h hl).1.false,p.2,fun h => (strict _ h hr).2.false,
    (horiz _ hl).1.le,hwi.1.1,hwi.1.2,(horiz _ hr).2.le,d,hC.pos,hd,full,?_⟩
  have h (z : Boxes.Plane) (hz : z ∈ Z) (hy : z.1 ∈ Icc p.1 p.2) : z ∈ K :=
    hC.restrict p hp ⟨hz,hit z hz hy⟩
  rcases hK with hA | hN
  · exact .inl (hA ▸ h)
  · exact .inr (hN ▸ h)

end Quadrisecants.Face
