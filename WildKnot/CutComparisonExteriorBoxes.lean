module

public import WildKnot.CutComparisonExterior

@[expose] public section

/-!
# Removing a common closed neighborhood

A closed box is given by three pairs of linear inequalities. Its complement
has a six-member convex cover. Finite intersections then give finite convex
covers for complements of finite unions of closed boxes.
-/

namespace WildKnot.Energy
noncomputable section
open Set Metric Filter

namespace ConvexCover

def coord : Fin 3 → Ambient →L[ℝ] ℝ :=
  ![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),
    Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ),
    ContinuousLinearMap.snd ℝ ℂ ℝ]

def box (x : Ambient) (d : ℝ) : Set Ambient :=
  {y | ∀ i, |coord i y - coord i x| ≤ d}

theorem box_inside (x : Ambient) {d : ℝ} (hd : 0 < d) :
    box x (d/3) ⊆ ball x d := by
  intro y hy
  have h₁ : |y.1.re - x.1.re| ≤ d/3 := hy 0
  have h₂ : |y.1.im - x.1.im| ≤ d/3 := hy 1
  have h₃ : |y.2 - x.2| ≤ d/3 := hy 2
  rw [mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs]
  apply max_lt
  · apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    rw [Complex.sub_re,Complex.sub_im]
    linarith
  · linarith

theorem center (x : Ambient) {d : ℝ} (hd : 0 < d) : x ∈ interior (box x d) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen (⋂ i, {y | |coord i y - coord i x| < d}) :=
    isOpen_iInter_of_finite fun i =>
      isOpen_lt (((coord i).continuous.sub continuous_const).abs) continuous_const
  refine mem_of_superset (ho.mem_nhds (mem_iInter.mpr fun i => ?_)) ?_
  · simp [hd]
  · exact fun y hy i => le_of_lt (mem_iInter.mp hy i)

theorem closed_box (x : Ambient) (d : ℝ) : IsClosed (box x d) := by
  rw [show box x d = ⋂ i, {y | |coord i y - coord i x| ≤ d} by ext; simp [box]]
  exact isClosed_iInter fun i =>
    isClosed_le (((coord i).continuous.sub continuous_const).abs) continuous_const

def outside (x : Ambient) (d : ℝ) : ConvexCover (box x d)ᶜ where
  J := Fin 3 × Bool
  U i := if i.2 then {y | coord i.1 x + d < coord i.1 y}
    else {y | coord i.1 y < coord i.1 x - d}
  isOpen i := by
    split
    · exact isOpen_lt continuous_const (coord _).continuous
    · exact isOpen_lt (coord _).continuous continuous_const
  convex i := by
    split
    · exact convex_halfSpace_gt (coord _).isLinear _
    · exact convex_halfSpace_lt (coord _).isLinear _
  sub i := by
    intro y hy h
    have hh := abs_le.mp (h i.1)
    split at hy
    · change coord i.1 x + d < coord i.1 y at hy
      linarith
    · change coord i.1 y < coord i.1 x - d at hy
      linarith
  cover y h := by
    change ¬ ∀ i, |coord i y - coord i x| ≤ d at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    rcases lt_abs.mp hi with lt|gt
    · refine ⟨(i,true),?_⟩
      change coord i x + d < coord i y
      linarith
    · refine ⟨(i,false),?_⟩
      change coord i y < coord i x - d
      linarith

theorem thick_neighborhood {K : Curves} {V : Set Ambient} (ho : IsOpen V) (h : range K ⊆ V) :
    ∃ Z : Set Ambient, IsClosed Z ∧ range K ⊆ interior Z ∧ Z ⊆ V ∧ Nonempty (ConvexCover Zᶜ) := by
  classical
  choose d hd hs using fun x : Circle =>
    Metric.isOpen_iff.mp ho (K x) (h (mem_range_self x))
  let B (x : Circle) := box (K x) (d x/3)
  have hc : range K ⊆ ⋃ i, interior (B i) := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨x,center _ (div_pos (hd x) (by norm_num))⟩
  obtain ⟨s,hcov⟩ := (isCompact_range K.continuous).elim_finite_subcover _
    (fun _ => isOpen_interior) hc
  refine ⟨⋃ i : s, B i.val,isClosed_iUnion_of_finite (fun _ => closed_box _ _),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hcov hx)
    exact interior_mono (subset_iUnion (fun i : s => B i.val) ⟨i,hi⟩) hx
  · exact iUnion_subset fun i => (box_inside _ (hd i.val)).trans (hs i.val)
  · rw [compl_iUnion]
    exact ⟨iInter _ fun _ => outside _ _⟩

theorem closed_neighborhood {K : Curves} {V : Set Ambient} (ho : IsOpen V) (h : range K ⊆ V) :
    ∃ Z : Set Ambient, IsClosed Z ∧ range K ⊆ Z ∧ Z ⊆ V ∧ Nonempty (ConvexCover Zᶜ) := by
  obtain ⟨Z,hz,hk,hs,ht⟩ := thick_neighborhood ho h
  exact ⟨Z,hz,hk.trans interior_subset,hs,ht⟩

end ConvexCover
end
end WildKnot.Energy
