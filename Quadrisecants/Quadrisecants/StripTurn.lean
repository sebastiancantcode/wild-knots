import Quadrisecants.Winding

/-!
# Boundary turn on vertical strips

On columns that miss all coincidences the accumulated turn is
locally constant. Its jump from the left edge to the right is nonzero.
-/

namespace Quadrisecants.Face

open Set Angular
noncomputable section

theorem Edge.restrict {p : ℝ → ℂ} {a b c d : ℝ} (h : Edge p a b)
    (hs : Icc c d ⊆ Icc a b) : Edge p c d :=
  ⟨h.1.mono hs, fun t ht => h.2 t (hs ht)⟩

namespace Crossing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ} (c : Crossing γ B)

def directions : ℝ → ℝ → ℂ := phase c.σ (c.σ ∘ c.k) ∘ c.k

def clearColumns : Set ℝ :=
  (Prod.fst '' zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v))ᶜ

def accumulated (x : ℝ) : ℝ := turn c.directions c.a x c.u c.v

theorem clear_open : IsOpen c.clearColumns :=
  (c.data.compact.image continuous_fst).isClosed.isOpen_compl

theorem clear_edges : c.a ∈ c.clearColumns ∧ c.b ∈ c.clearColumns := by
  constructor
  · rintro ⟨z,hz,e⟩
    exact (c.data.inside hz).1.1.ne e.symm
  · rintro ⟨z,hz,e⟩
    exact (c.data.inside hz).1.2.ne e

theorem strip {x y : ℝ} (ax : c.a ≤ x) (xy : x ≤ y) (yb : y ≤ c.b) :
    c.accumulated y = c.accumulated x + turn c.directions x y c.u c.v := by
  have hb : Edge (fun s => c.directions s c.u) c.a c.b := c.edges.1
  have ht : Edge (fun s => c.directions s c.v) c.a c.b := c.edges.2.1
  exact turn_vertical ⟨ax,xy⟩ (hb.restrict (Icc_subset_Icc_right yb))
    (ht.restrict (Icc_subset_Icc_right yb))

theorem jump : c.accumulated c.a ≠ c.accumulated c.b := by
  have h := c.strip le_rfl c.ab.le le_rfl
  obtain ⟨n,⟨hn,eq⟩,_⟩ := c.winding
  change turn c.directions c.a c.b c.u c.v = _ at eq
  rw [eq] at h
  have ne : (n : ℝ) * (2 * Real.pi) ≠ 0 := mul_ne_zero
    (Int.cast_ne_zero.mpr hn) Real.two_pi_pos.ne'
  intro he
  exact ne (by linarith)

theorem constant_on_strip {x y : ℝ} (ax : c.a ≤ x) (xy : x ≤ y) (yb : y ≤ c.b)
    (hs : Icc x y ⊆ c.clearColumns) : c.accumulated x = c.accumulated y := by
  have sub := Icc_subset_Icc ax yb
  have off : c.pole ∉ c.k '' Icc x y ∪ c.k '' Icc c.u c.v :=
    fun h => c.off (h.imp (fun e => image_mono sub e) id)
  have lifts : BoundaryLift c.directions x y c.u c.v := by
    by_contra hn
    obtain ⟨s,hs',t,ht,e⟩ := box_hit c.plane xy c.uv.le
      (c.ck.mono (sub.trans c.left)) (c.ck.mono c.right) off hn
    apply hs hs'
    refine ⟨(s,t),?_,rfl⟩
    rw [← c.data.sphere_eq]
    exact ⟨⟨sub hs',ht⟩,e⟩
  rw [c.strip ax xy yb, lifts.turn_zero xy c.uv.le, add_zero]

end Crossing
end
end Quadrisecants.Face

