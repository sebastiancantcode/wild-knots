import Quadrisecants.LiftedSplitFineness

/-!
# Reading grid walks in a group-valued path system

Inside a convex neighborhood all values are differences of a single
potential. Endpoint corrections from rounding the vertices then telescope
on the entire path. A single conjugation corrects the rounded basepoint.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set Metric Filter unitInterval Axis
noncomputable section

variable {H : Type*} [Group H] {U D : Set Space}
    {n : ℕ} {b p q : Cube}

structure Rule (U : Set Space) (H : Type*) [Group H] where
  read : C(I, Space) → H
  split : ∀ {a b : Space} (r : Path a b), range r ⊆ U → ∀ i j k : I,
    read (r.subpath i j).toContinuousMap * read (r.subpath j k).toContinuousMap =
      read (r.subpath i k).toContinuousMap
  convex : ∀ D : Set Space, Convex ℝ D → D ⊆ U → ∃ d : Space → H,
    ∀ r : C(I,Space), (∀ i, r i ∈ D) → read r = (d (r 0))⁻¹ * d (r 1)

def line (x y : Space) : C(I,Space) := (Path.segment x y).toContinuousMap

theorem line_mem {x y : Space} (cv : Convex ℝ D)
    (hx : x ∈ D) (hy : y ∈ D) (i : I) : line x y i ∈ D := by
  apply cv.segment_subset hx hy
  rw [← Path.range_segment]
  exact mem_range_self i

theorem vertex_vert (h : Vert b p) : vertex n p ∈ cell n b := by
  have u (i : Fin 3) : coord p i = coord b i ∨ coord p i = coord b i + 1 := by
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  constructor
  · intro i
    apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ 2^n)
    exact Int.cast_le.mpr (by have := u i; omega)
  · intro i
    apply div_le_div_of_nonneg_right _ (by positivity : (0:ℝ) ≤ 2^n)
    have hi : coord p i ≤ coord b i + 1 := by have := u i; omega
    exact_mod_cast hi

theorem leg_adj_x (hp : Vert b p) (hq : Vert b q) :
    p = (q.1,p.2) ∨ tip (x,p) = (q.1,p.2) ∨ tip (x,q.1,p.2) = p := by
  obtain ⟨i,j,k⟩ := p
  simp [tip]
  have hi : i = b.1 ∨ i = b.1+1 := hp.1
  have := hq.1
  omega

theorem walk_induction {P : Cube → Cube → Word → Prop}
    (hp : Vert b p) (hq : Vert b q)
    (same : ∀ p, Vert b p → P p p 1)
    (extend : ∀ a p, Vert b p → Vert b (tip (a,p)) →
      P p (tip (a,p)) (FreeGroup.of (a,p)))
    (rev : ∀ p q w, P p q w → P q p w⁻¹)
    (comp : ∀ p q r v w, P p q v → P q r w → P p r (v*w)) :
    P p q (walk p q) := by
  have leg' (a : Axis) (p q : Cube) (hp : Vert b p) (hq : Vert b q)
      (adj : p = q ∨ tip (a,p) = q ∨ tip (a,q) = p) : P p q (leg a p q) := by
    rcases adj with rfl|rfl|rfl
    · rw [leg,ite_eq_left rfl]
      exact same p hp
    · rw [leg,ite_eq_right (tip_ne a p).symm,ite_eq_left rfl]
      exact extend a p hp hq
    · have ne : tip (a,tip (a,q)) ≠ q := by
        obtain ⟨i,j,k⟩ := q
        cases a <;> simp [tip] <;> omega
      rw [leg,ite_eq_right (tip_ne a q),ite_eq_right ne]
      exact rev _ _ _ (extend a q hq hp)
  have h₁ : Vert b (q.1,p.2) := ⟨hq.1,hp.2⟩
  have h₂ : Vert b (q.1,q.2.1,p.2.2) := ⟨hq.1,hq.2.1,hp.2.2⟩
  refine comp _ _ _ _ _ (comp _ _ _ _ _
    (leg' x _ _ hp h₁ (leg_adj_x hp hq)) (leg' y _ _ h₁ h₂ ?_)) (leg' z _ _ h₂ hq ?_)
  · obtain ⟨i,j,k⟩ := p
    simp [tip]
    have hj : j = b.2.1 ∨ j = b.2.1 + 1 := hp.2.1
    have := hq.2.1
    omega
  · obtain ⟨i,j,k⟩ := q
    simp [tip]
    have hk : k = b.2.2 ∨ k = b.2.2 + 1 := hq.2.2
    have := hp.2.2
    omega

def edgeLine (n : ℕ) (e : Edge) : C(I,Space) := line (vertex n e.2) (vertex n (tip e))

theorem edgeLine_mem (n : ℕ) (e : Edge) (i : I) : edgeLine n e i ∈ edgeCell n e :=
  line_mem (edgeCell_convex _ _) (vertexCell_edge n e rfl) (tipCell_edge n e rfl) i

namespace Rule
variable (R : Rule U H)

def edge (n : ℕ) (e : Edge) := R.read (edgeLine n e)

def Exact (d : Space → H) (D : Set Space) : Prop :=
  ∀ r : C(I,Space), (∀ i, r i ∈ D) → R.read r = (d (r 0))⁻¹ * d (r 1)

variable {R} {d : Space → H}

theorem Exact.line_eq (hd : R.Exact d D) (cv : Convex ℝ D) {x y : Space}
    (hx : x ∈ D) (hy : y ∈ D) : R.read (line x y) = (d x)⁻¹ * d y := by
  have h := hd _ (line_mem cv hx hy)
  simpa only [line, Path.coe_toContinuousMap, Path.source, Path.target] using h

theorem Exact.walk_eq (hd : R.Exact d D) (cv : Convex ℝ D) (hb : cell n b ⊆ D)
    (hp : Vert b p) (hq : Vert b q) :
    FreeGroup.lift (R.edge n) (walk p q) = (d (vertex n p))⁻¹ * d (vertex n q) := by
  apply walk_induction (P := fun p q w => FreeGroup.lift (R.edge n) w =
    (d (vertex n p))⁻¹ * d (vertex n q)) hp hq
  · intro a _
    rw [map_one,inv_mul_cancel]
  · intro a p h k
    rw [FreeGroup.lift_apply_of]
    exact hd.line_eq cv (hb (vertex_vert h)) (hb (vertex_vert k))
  · intro p q w h
    rw [map_inv,h,mul_inv_rev,inv_inv]
  · intro p q r v w h k
    rw [map_mul,h,k,mul_assoc,mul_inv_cancel_left]

theorem square (R : Rule U H) (n : ℕ) (f : Face) (sub : faceCell n f ⊆ U) :
    Square (R.edge n) f := by
  obtain ⟨a,p⟩ := f
  have b : a.next ≠ a := by cases a <;> decide
  have c : a.prev ≠ a := by cases a <;> decide
  have bc : a.next ≠ a.prev := by cases a <;> decide
  let D := faceCell n (a,p)
  have cv := faceCell_convex n (a,p)
  obtain ⟨d,hd⟩ := R.convex _ cv sub
  change Exact R d D at hd
  have read (e : Edge) (h : edgeCell n e ⊆ D) :
      R.edge n e = (d (vertex n e.2))⁻¹ * d (vertex n (tip e)) :=
    hd.line_eq cv (h (vertexCell_edge n e rfl)) (h (tipCell_edge n e rfl))
  have hb := edgeCell_face_below n b bc c.symm (tip (a.prev,p))
  have hc := edgeCell_face_below n c bc.symm b.symm (tip (a.next,p))
  rw [below_tip] at hb hc
  simp only [Square,first,second,cornerPath,map_mul,FreeGroup.lift_apply_of,
    read _ (edgeCell_face n c p),read _ (edgeCell_face n b p),read _ hb,read _ hc,
    mul_assoc,mul_inv_cancel_left,tip_comm a.prev a.next p]

end Rule
end
end Quadrisecants.LiftedSplit.Grid.Twist
