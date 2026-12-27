module

public import Product.MPrism

@[expose] public section

/-!
# Sliding edges into a slice

Choose one path from each point of the second factor to a fixed point c.
Sliding an edge along these paths introduces an extra vertical chain,
whose twisted boundary is supported at c. Sweep this chain around a
horizontal loop with nontrivial transport. Up to a boundary it is now
supported in the slice through c.
-/

namespace WildKnot.Multiplicity
open PathBar PathBar.Total Energy Chains
noncomputable section

variable {X F : Type} [TopologicalSpace X] [TopologicalSpace F]
    (q : C(X × F,Target)) (r : ℕ) (c : F) (s : ∀ i : F, Path i c)
    {x y : X} {u v : F} (d : Path x y) (b : Path u v)

def LoopsBound (p : C(X,Target)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ z : X, ∃ e : Path z z,
    0 < turns (e.map p.continuous) ∧ height (p z) - B ≤ edgeMin p e

theorem unit_order {k : Coeff} (h : 0 < k.order) :
    k - 1 ≠ 0 ∧ ((k - 1)⁻¹).order = 0 := by
  open HahnSeries in
    have hn : k - 1 ≠ 0 := by
      intro he
      rw [sub_eq_zero.mp he,order_one] at h
      exact (lt_irrefl _ h)
    have ho : (k-1).order ≤ 0 := by
      apply order_le_of_coeff_ne_zero
      rw [coeff_sub,coeff_eq_zero_of_lt_order h,coeff_one]
      simp
    have hl := min_order_le_order_add (x := k) (y := -(1:Coeff))
      (by rw [← sub_eq_add_neg]; exact hn)
    rw [order_neg,order_one,min_eq_right h.le,← sub_eq_add_neg] at hl
    have e := order_mul hn (inv_ne_zero hn)
    rw [mul_inv_cancel₀ hn,order_one,le_antisymm ho hl,zero_add] at e
    exact ⟨hn,e.symm⟩

theorem loop_order {e : Path y y} (hr : 0 < r)
    (ht : 0 < turns (e.map (q.comp (slice c)).continuous)) :
    0 < (tr q r (hor e c)).order := by
  change 0 < (transport (q.comp (slice c)) angleRoutes (character r) e).order
  apply (Int.cast_lt (R := ℝ)).mp
  rw [Int.cast_zero,transport_order]
  exact mul_pos (Int.cast_pos.mpr ht) (Nat.cast_pos.mpr hr)

def sweep (e : Path y y) :=
  (tr q r (hor e c)-1)⁻¹ •
    (box e b + tr q r (vert b y) • box e (s v) - box e (s u))

theorem sweep_bd (e : Path y y) (ht : tr q r (hor e c)-1 ≠ 0) :
    faceBd q angleRoutes (character r) (sweep q r c s b e) =
      arrow (vert b y) + tr q r (vert b y) • arrow (vert (s v) y) - arrow (vert (s u) y) +
      (tr q r (hor e c)-1)⁻¹ • (tr q r (vert (s u) y) • arrow (hor e c) -
        tr q r (vert b y) • (tr q r (vert (s v) y) • arrow (hor e c))) := by
  let R := arrow (vert b y) + tr q r (vert b y) • arrow (vert (s v) y) - arrow (vert (s u) y)
  have hh : faceBd q angleRoutes (character r)
      (box e b + tr q r (vert b y) • box e (s v) - box e (s u)) =
      (tr q r (hor e c)-1) • R + (tr q r (vert (s u) y) • arrow (hor e c) -
        tr q r (vert b y) • (tr q r (vert (s v) y) • arrow (hor e c))) := by
    rw [map_sub,map_add,map_smul,bd_box,bd_box,bd_box,tr_loop q r (s u) e,
      tr_loop q r (s v) e]
    simp only [R,sub_smul,one_smul,smul_sub,smul_add]
    rw [smul_comm (tr q r (vert b y)) (tr q r (hor e c))]
    abel
  rw [sweep,map_smul,hh,smul_add,inv_smul_smul₀ ht]

variable (l : ∀ z : X, Path z z)

def slide :=
  box d (s u) - simplex (lo d b) + tr q r (hor d u) • sweep q r c s b (l y)

def K : (X × F →₀ Coeff) →ₗ[Coeff] (Arrow (X × F) →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun w => -arrow (vert (s w.2) w.1)

theorem K_vertex (i : X) (j : F) : K c s (vertex (i,j)) = -arrow (vert (s j) i) := by
  rw [K,vertex,Finsupp.linearCombination_single,one_smul]

theorem slide_bd (ht : tr q r (hor (l y) c)-1 ≠ 0) :
    arrow (d.prod b) - (faceBd q angleRoutes (character r) (slide q r c s d b l) +
      K c s (vertexBd q angleRoutes (character r) (arrow (d.prod b)))) =
    tr q r (vert (s u) x) • arrow (hor d c) -
    tr q r (hor d u) • ((tr q r (hor (l y) c)-1)⁻¹ •
      (tr q r (vert (s u) y) • arrow (hor (l y) c) -
        tr q r (vert b y) • (tr q r (vert (s v) y) • arrow (hor (l y) c)))) := by
  have hh : transport q angleRoutes (character r) (d.prod b) = _ := tr_lo q r d b
  rw [slide,map_add,map_sub,map_smul,bd_box,bd_lo,sweep_bd _ _ _ _ _ _ ht,
    vertexBd_arrow,map_sub,map_smul,K_vertex,K_vertex,hh]
  simp only [smul_add,smul_sub,smul_neg,mul_smul]
  abel

def H : (Arrow (X × F) →₀ Coeff) →ₗ[Coeff] (C(Δ,X × F) →₀ Coeff) :=
  Finsupp.linearCombination Coeff fun a =>
    slide q r c s (a.p.map continuous_fst) (a.p.map continuous_snd) l

theorem H_arrow : H q r c s l (arrow (d.prod b)) = slide q r c s d b l := by
  rw [H,arrow,Finsupp.linearCombination_single,one_smul]
  rfl

end
end WildKnot.Multiplicity
