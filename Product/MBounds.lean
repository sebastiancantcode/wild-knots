module

public import Product.MSlide

@[expose] public section

/-!
# Uniform estimates for sliding

The only possible loss of filtration comes from sweeping around the
horizontal loops. A uniform lower bound relative to their initial height
therefore suffices, independently of the choice of reference routes.
-/

namespace WildKnot.Multiplicity
open PathBar PathBar.Total Energy Chains Chains.AngularChange
noncomputable section

variable {X F : Type} [TopologicalSpace X] [TopologicalSpace F]
    (q : C(X × F,Target)) (r : ℕ) (c : F) (s : ∀ i : F, Path i c)
    {x y : X} {u v : F} (d : Path x y) (b : Path u v)
    (h : ∀ i j, (q (i,j)).1 = (q (i,c)).1)

include h

theorem diag_le :
    edgeMin q (d.prod b) ≤
      edgeMin (q.comp (slice c)) d - height (q (x,c)) + height (q (x,u)) := by
  obtain ⟨t,ht⟩ := min_attained (lift (q.comp (slice c)) d).toContinuousMap
  change edgeMin (q.comp (slice c)) d = lift (q.comp (slice c)) d t at ht
  have h' := path_height q c h (d.prod b) t
  change lift q (d.prod b) t - height (q (x,u)) =
    lift (q.comp (slice c)) d t - height (q (x,c)) at h'
  rw [ht,← h',sub_add_cancel]
  exact edge_le _ _ _

theorem diag_end :
    edgeMin q (d.prod b) * r ≤ height (q (y,u)) * r + ((tr q r (hor d u)).order : ℝ) := by
  have hd := diag_le q c d b h
  have hh := path_height q c h (hor d u) 1
  change lift q (hor d u) 1 - height (q (x,u)) =
    lift (q.comp (slice c)) d 1 - height (q (x,c)) at hh
  rw [Path.target,Path.target,edgeEnd_eq,edgeEnd_eq] at hh
  have hl := edge_right (q.comp (slice c)) d
  change edgeMin (q.comp (slice c)) d ≤ height ((q.comp (slice c)) y) + _ at hl
  rw [tr,transport_order,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith

theorem vert_end (z : X) :
    height (q (z,u)) * r ≤ height (q (z,v)) * r + ((tr q r (vert b z)).order : ℝ) := by
  rw [tr,transport_order,← add_mul]
  exact mul_le_mul_of_nonneg_right
    ((vert_weight q b c h z).trans (edge_right q (vert b z))) (Nat.cast_nonneg _)

variable (l : ∀ z : X, Path z z) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z, height (q (z,c)) - B ≤ edgeMin (q.comp (slice c)) (l z))
    (ht : ∀ z, ((tr q r (hor (l z) c)-1)⁻¹).order = 0)

include hb in
theorem sweep_box (z : X) :
    Good ((height (q (z,u))-B)*r) (wt₂ q r) (fun _ => True) (box (l z) b) := by
  apply good_box q r (l z) b c h
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [hb z]

include hb ht in
theorem sweep_good :
    Good ((height (q (y,u))-B)*r) (wt₂ q r) (fun _ => True) (sweep q r c s b (l y)) := by
  apply scale (a := (height (q (y,u))-B)*r)
  · refine Good.sub (Good.add (sweep_box q r c b h l B hb y) ?_)
      (sweep_box q r c (s u) h l B hb y)
    apply scale (sweep_box q r c (s v) h l B hb y)
    rw [sub_mul,sub_mul]
    linarith [vert_end q r c b h y]
  · rw [ht,Int.cast_zero,add_zero]

include hB hb ht in
theorem slide_good :
    Good (edgeMin q (d.prod b)*r + -(B*r)) (wt₂ q r) (fun _ => True)
      (slide q r c s d b l) := by
  have hd : edgeMin q (d.prod b)*r + -(B*r) ≤
      (edgeMin (q.comp (slice c)) d - height (q (x,c)) + height (q (x,u))) * r := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (diag_le q c d b h) (Nat.cast_nonneg _))
    exact add_le_of_nonpos_right (neg_nonpos.mpr (mul_nonneg hB (Nat.cast_nonneg _)))
  refine Good.add ((good_box q r d (s u) c h hd).sub (good_lo q r d b c h hd)) ?_
  apply scale (sweep_good q r c s b h l B hb ht)
  rw [sub_mul]
  linarith [diag_end q r c d b h]

include hB hb ht in
theorem H_bound (a : Arrow (X × F)) (i : C(Δ,X × F))
    (ha : H q r c s l (Finsupp.single a 1) i ≠ 0) :
    wt₁ q r a + -(B*r) ≤ wt₂ q r i + ((H q r c s l (Finsupp.single a 1) i).order : ℝ) := by
  obtain ⟨⟨x,u⟩,⟨y,v⟩,a⟩ := a
  have hh := slide_good q r c s (a.map continuous_fst) (a.map continuous_snd) h l B hB hb ht
  rw [H,Finsupp.linearCombination_single,one_smul] at ha ⊢
  exact (hh i ha).2

include hB in
theorem K_bound (a : X × F) (i : Arrow (X × F)) (ha : K c s (Finsupp.single a 1) i ≠ 0) :
    wt₀ q r a + -(B*r) ≤ wt₁ q r i + ((K c s (Finsupp.single a 1) i).order : ℝ) := by
  obtain ⟨x,u⟩ := a
  change K c s (vertex (x,u)) i ≠ 0 at ha
  change _ ≤ _ + ((K c s (vertex (x,u)) i).order : ℝ)
  rw [K_vertex,Finsupp.neg_apply] at ha ⊢
  rw [HahnSeries.order_neg]
  have hh : Good (wt₀ q r (x,u) + -(B*r)) (wt₁ q r) (fun _ => True)
      (arrow (vert (s u) x)) :=
    Good.single trivial ((add_le_of_nonpos_right
      (neg_nonpos.mpr (mul_nonneg hB (Nat.cast_nonneg _)))).trans
      (mul_le_mul_of_nonneg_right (vert_weight q (s u) c h x) (Nat.cast_nonneg r)))
  exact (hh i (neg_ne_zero.mp ha)).2

end
end WildKnot.Multiplicity
