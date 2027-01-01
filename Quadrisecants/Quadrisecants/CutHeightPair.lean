import Quadrisecants.CutHeightGlue
import Quadrisecants.CutHeightOrder

/-! The portions of the original arc away from the two open chart
balls form disjoint compact sets with prescribed signs. -/

namespace Quadrisecants.EndCollar.CutHeight
open Set Metric
noncomputable section

variable {Y : Type*} [MetricSpace Y] {U : Set Y} {f : ℝ → Y} {a b p c d : ℝ}

theorem pair (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (ac : a < c) (cp : c < p) (pd : p < d) (db : d < b)
    (ou : IsOpen U) (small : f '' Icc c d ⊆ U)
    (B C : CutBall (f '' Icc a b))
    (bc : B.center = f c) (cd : C.center = f d)
    (subB : B.solid ⊆ U) (subC : C.solid ⊆ U) (sep : Disjoint B.solid C.solid)
    (mB : f p ∉ B.solid) (mC : f p ∉ C.solid)
    (left : ∀ t ∈ Icc a b, f t ∈ B.solid → (0 < B.height (f t) ↔ t ∈ Ioo c d))
    (right : ∀ t ∈ Icc a b, f t ∈ C.solid → (0 < C.height (f t) ↔ t ∈ Ioo c d)) :
    ∃ P : CutHeight (f '' Icc a b) (f p) U, P.left = B ∧ P.right = C := by
  let holes := B.hole ∪ C.hole
  let tails := Icc a c ∪ Icc d b
  let A := Uᶜ ∪ ((f '' tails) \ holes)
  let D := (f '' Icc c d) \ holes
  have mid : Icc c d ⊆ Icc a b := Icc_subset_Icc ac.le db.le
  have out : tails ⊆ Icc a b := union_subset
    (Icc_subset_Icc_right (cp.trans (pd.trans db)).le)
    (Icc_subset_Icc_left (ac.trans (cp.trans pd)).le)
  have oh : IsOpen holes := B.isOpen.union C.isOpen
  have ca : IsClosed A := ou.isClosed_compl.union
    (((isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hf.mono out)).isClosed.sdiff oh)
  have closed : IsClosed D :=
    (isCompact_Icc.image_of_continuousOn (hf.mono mid)).isClosed.sdiff oh
  have inner {t : ℝ} (ht : t ∈ Icc c d) (h : f t ∉ holes) : t ∈ Ioo c d :=
    ⟨ht.1.lt_of_ne (fun z => h (Or.inl ((bc.trans (congrArg f z)) ▸ B.center_mem))),
      ht.2.lt_of_ne (fun z => h (Or.inr ((cd.trans (congrArg f z.symm)) ▸ C.center_mem)))⟩
  have apart {t : ℝ} (ht : t ∈ tails) (h : t ∈ Ioo c d) : False :=
    ht.elim (fun u => h.1.not_ge u.2) (fun u => h.2.not_ge u.1)
  have dis : Disjoint A D := by
    apply disjoint_left.mpr
    rintro y hy ⟨⟨t,ht,rfl⟩,miss⟩
    rcases hy with h | ⟨⟨s,hs,eq⟩,_⟩
    · exact h (small (mem_image_of_mem _ ht))
    exact apart (hi (out hs) (mid ht) eq ▸ hs) (inner ht miss)
  have pos : f p ∈ D := ⟨⟨p,⟨cp.le,pd.le⟩,rfl⟩,fun h =>
    h.elim (fun u => mB (B.hole_subset u)) (fun u => mC (C.hole_subset u))⟩
  have cover : f '' Icc a b ⊆ (A ∪ D) ∪ (B.solid ∪ C.solid) := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases h : f t ∈ holes
    · exact Or.inr (union_subset_union B.hole_subset C.hole_subset h)
    left
    rcases le_total t c with k | k
    · exact Or.inl (Or.inr ⟨⟨t,Or.inl ⟨ht.1,k⟩,rfl⟩,h⟩)
    rcases le_total d t with m | m
    · exact Or.inl (Or.inr ⟨⟨t,Or.inr ⟨m,ht.2⟩,rfl⟩,h⟩)
    exact Or.inr ⟨⟨t,⟨k,m⟩,rfl⟩,h⟩
  have signs (Z : CutBall (f '' Icc a b)) (sub : Z.solid ⊆ U) (incl : Z.hole ⊆ holes)
      (axis : ∀ t ∈ Icc a b, f t ∈ Z.solid → (0 < Z.height (f t) ↔ t ∈ Ioo c d)) :
      (∀ y ∈ A ∩ Z.solid, Z.height y < 0) ∧ (∀ y ∈ D ∩ Z.solid, 0 < Z.height y) := by
    constructor
    · rintro y ⟨off | ⟨⟨t,ht,rfl⟩,miss⟩,hit⟩
      · exact (off (sub hit)).elim
      have notPos := mt (axis t (out ht) hit).mp (apart ht)
      apply (not_lt.mp notPos).lt_of_ne
      intro hz
      have he := (Z.height_zero hit (mem_image_of_mem _ (out ht))).mp hz
      exact miss (incl (he.symm ▸ Z.center_mem))
    · rintro _ ⟨⟨⟨t,ht,rfl⟩,miss⟩,hit⟩
      exact (axis t (mid ht) hit).mpr (inner ht miss)
  obtain ⟨ba,bd⟩ := signs B subB subset_union_left left
  obtain ⟨ea,ed⟩ := signs C subC subset_union_right right
  exact glue B C subB subC sep ca closed dis subset_union_left pos cover ba bd ea ed

end
end Quadrisecants.EndCollar.CutHeight
