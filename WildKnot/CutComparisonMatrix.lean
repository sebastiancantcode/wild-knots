module

public import WildKnot.CutComparisonCharacter

@[expose] public section

/-!
# Deck boundary matrices of the relative narrow singular complex

The matrices here are defined by alternating singular faces followed by the
relative projection. All rows, shifts, and the chain identity are proved
directly from the singular definitions.
-/

open Set

namespace WildKnot.Cut.Orbit
open Standard Singular
noncomputable section

variable {η : ℝ} {n : ℕ} {r : ℕ} {L : Lift η}

theorem face_of_support {σ : Simplex E (n+1)} {τ : Simplex E n}
    (h : τ ∈ (boundary n (gen σ)).support) : ∃ i, σ.face i = τ := by
  classical
  by_contra! hh
  rw [Finsupp.mem_support_iff,boundary_gen,Finsupp.finsetSum_apply] at h
  exact h (Finset.sum_eq_zero fun i _ => by simp [gen,Ne.symm (hh i)])

theorem clean_boundary {x : Chain E (n+1)} (h : clean L x) :
    clean L (boundary n x) := by
  classical
  intro τ hτ
  rw [Finsupp.mem_support_iff,sum_gens x,map_sum,Finsupp.finsetSum_apply] at hτ
  by_contra hb
  apply hτ
  apply Finset.sum_eq_zero
  intro σ hσ
  rw [map_smul,Finsupp.smul_apply]
  have hz : boundary n (gen σ) τ = 0 := by
    by_contra hn
    obtain ⟨i,rfl⟩ := face_of_support (Finsupp.mem_support_iff.mpr hn)
    exact hb ((h σ hσ).face i)
  rw [hz,smul_zero]

theorem height_face {σ : Simplex E (n+1)} (hs : ¬Side σ) {i}
    (ht : ¬Side (σ.face i)) : floorHeight σ ≤ floorHeight (σ.face i) := by
  obtain ⟨u,hu,he⟩ := (least ht).1
  exact (least hs).2 ⟨ins i u,(ins_sum i u).trans hu,he⟩

theorem read_boundary_shift {σ : Simplex E (n+1)} (hg : Good L σ) (k : ℤ) :
    read L n (boundary n (gen (shift k σ))) =
      Deck.translate k (read L n (boundary n (gen σ))) := by
  simp only [boundary_gen,map_sum,map_smul,read_gen,shift_face]
  exact Finset.sum_congr rfl fun i _ => by rw [atom_shift k (hg.face i)]

/-- The upper simplex has one more vertex than each face. -/
def matrix (L : Lift η) (r n : ℕ) :
    Deck.Matrix r (weight r : Index L (n+1) → ℝ) (weight r : Index L n → ℝ) 0 where
  col i := read L n (boundary n (gen i.val))
  bound i p hp := by
    obtain ⟨j,hj⟩ := face_of_support (read_support hp)
    rw [add_zero,height_decode,← hj]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact height_face i.property.2.1 (hj ▸ decode_notSide p)

theorem act_e (i : Index L (n+1)) (k : ℤ) :
    (matrix L r n).act (Deck.e i k) = read L n (boundary n (gen (shift k i.val))) := by
  rw [Deck.Matrix.act_e,read_boundary_shift i.property.1]
  rfl

theorem act (x : Deck.Chain (Index L (n+1))) :
    (matrix L r n).act x = read L n (boundary n (absolute L (n+1) x)) := by
  have e : (matrix L r n).act =
      (read L n).comp ((boundary n).comp (absolute L (n+1))) := by
    apply Deck.linear_ext
    intro i k
    rw [act_e,LinearMap.comp_apply,LinearMap.comp_apply,abs_e]
  exact DFunLike.congr_fun e x

/-- The relative boundary commutes with projection on every narrow chain. -/
theorem act_read {x : Chain E (n+1)} (hx : clean L x) :
    (matrix L r n).act (read L (n+1) x) = read L n (boundary n x) := by
  have h := read_side (L := L) (boundary_mem (abs_read hx))
  rw [map_sub,map_sub,sub_eq_zero] at h
  exact (act _).trans h.symm

theorem square (x : Deck.Chain (Index L (n+2))) :
    (matrix L r n).act ((matrix L r (n+1)).act x) = 0 := by
  rw [act (r := r) x,act_read (clean_boundary (clean_abs _)),Singular.square,map_zero]

theorem chain (i : Index L (n+2)) :
    (matrix L r n).act ((matrix L r (n+1)).col i) = 0 := by
  rw [← Deck.Matrix.act_base]
  exact square _

theorem absolute_on_cut {a : ℝ} {x : Deck.Chain (Index L n)}
    (hx : ∀ p ∈ x.support, (r : ℝ) * a < Deck.ht r (weight r) p) :
    absolute L n x ∈ diskChains.onSet n (L.line.complement a) := by
  intro σ hσ u hu
  obtain ⟨p,hp,rfl⟩ := abs_support hσ
  obtain ⟨y,hy,he⟩ := (decode_good p).inside u hu
  refine ⟨y,⟨?_,hy⟩,he⟩
  have ht := hx p hp
  rw [height_decode] at ht
  have hmin := lt_of_mul_lt_mul_left ht (Nat.cast_nonneg _)
  exact hmin.trans_le ((least (decode_notSide p)).2 ⟨u,hu,congrArg Prod.fst he.symm⟩)

theorem cycle_mod_side {a : ℝ} {x : Deck.Chain (Index L (n+1))}
    (hx : ∀ p ∈ x.support, (r : ℝ) * a < Deck.ht r (weight r) p)
    (hz : (matrix L r n).act x = 0) :
    diskChains.d n (absolute L (n+1) x) ∈ diskChains.onSet n (side rim a) := by
  rw [side,diskChains.inter,AddSubgroup.mem_inf]
  refine ⟨diskChains.mono _ (show L.line.complement a ⊆ upper a from sdiff_subset)
    (diskChains.boundary _ _ _ (absolute_on_cut hx)),?_⟩
  have h := abs_read (clean_boundary (clean_abs x))
  rw [← act (r := r),hz,map_zero,sub_zero] at h
  exact h

theorem high_read {a : ℝ} {x : Chain E n}
    (hx : x ∈ diskChains.onSet n (L.line.complement a)) :
    Deck.High r (weight r) ((r : ℝ) * a) (read L n x) := by
  intro p hp
  obtain ⟨u,hu,he⟩ := (least (decode_notSide p)).1
  obtain ⟨y,hy,hy'⟩ := hx _ (read_support hp) u hu
  rw [height_decode,← he,Function.comp_apply,← hy']
  exact mul_le_mul_of_nonneg_left (le_of_lt hy.1) (Nat.cast_nonneg _)

/-- There is no additional geometric loss from the singular-to-simplicial
comparison in this model. The fill stays above b, exactly two mesh units
below the input cut. -/
theorem exact_cut (single : SingleLine L.line n)
    {b : ℝ} {x : Deck.Chain (Index L (n+1))}
    (hx : ∀ p ∈ x.support, (r : ℝ) * (b + 2*η) < Deck.ht r (weight r) p)
    (hz : (matrix L r n).act x = 0) :
    ∃ y, (matrix L r (n+1)).act y = x ∧ Deck.High r (weight r) ((r:ℝ) * b) y := by
  obtain ⟨y,hy,hf,he⟩ := clean_fill single b (absolute_on_cut hx)
    (clean_abs x) (cycle_mod_side hx hz)
  refine ⟨read L (n+2) y,?_,high_read hy⟩
  have h := read_side_above (L := L) he
  change read L (n+1) (absolute L (n+1) x - boundary (n+1) y) = 0 at h
  rw [map_sub,read_abs,sub_eq_zero] at h
  rw [act_read hf,← h]

theorem cut (hr : 0 < r) (hη : (r:ℝ)*η ≤ 1/32)
    (single : SingleLine L.line n) : Deck.Cut (matrix L r (n+1)) (matrix L r n) := by
  intro a x hz hx
  let b := a/(r:ℝ) - 2*η
  have hr' : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have he : (r:ℝ) * (b + 2*η) = a := by
    rw [show b + 2*η = a/(r:ℝ) by unfold b; ring, mul_div_cancel₀ _ hr']
  obtain ⟨y,hy,hw⟩ := exact_cut (b := b) single (by rw [he]; exact hx) hz
  exact ⟨y,hy,hw.weaken (by linarith)⟩

/-- The relative augmented target vanishes. -/
theorem cut_zero (hr : 0 < r) (hη : (r:ℝ)*η ≤ 1/32)
    (single : SingleLine L.line 0) :
    Deck.Cut (matrix L r 1) (Deck.zero r (weight r) Deck.emptyWeight 0) := by
  intro a x _ hx
  exact cut hr hη single a x (Subsingleton.elim _ _) hx

end
end WildKnot.Cut.Orbit
