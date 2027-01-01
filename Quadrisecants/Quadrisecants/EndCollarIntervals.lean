import Quadrisecants.EndCollarCut

/-!
# Endpoints of the retained interval

For every cut record the first and last parameter on the closed
diameter. The retained interval starts at the last parameter of
the left cut and ends at the first parameter of the right cut.
-/

namespace Quadrisecants.EndCollar
open Set CutBall
open scoped Classical
noncomputable section

variable {Y : Type*} [MetricSpace Y] {f : ℝ → Y} {a b p : ℝ} {W : Window a b p}

structure Intervals (f : ℝ → Y) (W : Window a b p)
    (B : W.sites → CutBall (f '' Icc a b)) where
  inj : InjOn f (Icc a b)
  base : p ∈ Icc a b
  miss : ∀ i, f p ∉ (B i).solid
  lower : W.sites → ℝ
  upper : W.sites → ℝ
  start : ∀ i, a < lower i
  left : ∀ i, lower i < i.val
  right : ∀ i, i.val < upper i
  stop : ∀ i, upper i < b
  solid : ∀ i, (B i).solid ∩ f '' Icc a b = f '' Icc (lower i) (upper i)
  hole : ∀ i, (B i).hole ∩ f '' Icc a b = f '' Ioo (lower i) (upper i)

namespace Intervals
variable {B : W.sites → CutBall (f '' Icc a b)} (D : Intervals f W B)

def lo : ℝ := if h : W.c ∈ W.sites then D.upper ⟨W.c,h⟩ else a
def hi : ℝ := if h : W.d ∈ W.sites then D.lower ⟨W.d,h⟩ else b

theorem left_eq {i : W.sites} (h : i.val = W.c) : D.lo = D.upper i := by
  have hc : W.c ∈ W.sites := h ▸ i.property
  rw [lo,dite_eq_left hc]
  exact congrArg D.upper (Subtype.ext h.symm)

theorem right_eq {i : W.sites} (h : i.val = W.d) : D.hi = D.lower i := by
  have hd : W.d ∈ W.sites := h ▸ i.property
  rw [hi,dite_eq_left hd]
  exact congrArg D.lower (Subtype.ext h.symm)

theorem before (i : W.sites) (h : i.val = W.c) : D.upper i < p := by
  by_contra! k
  have sub : p ∈ Icc (D.lower i) (D.upper i) := ⟨((D.left i).trans (h.trans_lt W.left)).le,k⟩
  exact D.miss i ((D.solid i).symm.subset (mem_image_of_mem f sub)).1

theorem after (i : W.sites) (h : i.val = W.d) : p < D.lower i := by
  by_contra! k
  have sub : p ∈ Icc (D.lower i) (D.upper i) :=
    ⟨k,((W.right.trans_eq h.symm).trans (D.right i)).le⟩
  exact D.miss i ((D.solid i).symm.subset (mem_image_of_mem f sub)).1

theorem low : a ≤ D.lo ∧ W.c < D.lo ∧ D.lo ≤ p := by
  unfold lo
  split
  · rename_i h
    let i : W.sites := ⟨W.c,h⟩
    exact ⟨(W.interior_sites i).1.le.trans (D.right i).le,D.right i,(D.before i rfl).le⟩
  · rename_i h
    have hc : W.c < a := lt_of_not_ge fun g => h ⟨Or.inl rfl,g,W.left.le.trans D.base.2⟩
    exact ⟨le_rfl,hc,D.base.1⟩

theorem high : p ≤ D.hi ∧ D.hi < W.d ∧ D.hi ≤ b := by
  unfold hi
  split
  · rename_i h
    let i : W.sites := ⟨W.d,h⟩
    exact ⟨(D.after i rfl).le,D.left i,(D.left i).le.trans (W.interior_sites i).2.le⟩
  · rename_i h
    have hd : b < W.d := lt_of_not_ge fun g => h ⟨Or.inr rfl,D.base.1.trans W.right.le,g⟩
    exact ⟨D.base.2,hd,le_rfl⟩

theorem nondegenerate (hab : a < b) : D.lo < D.hi := by
  obtain ⟨i,hi⟩ := W.nonempty_sites hab
  let j : W.sites := ⟨i,hi⟩
  rcases hi.1 with l|r
  · rw [D.left_eq (i := j) l]
    exact (D.before j l).trans_le D.high.1
  rw [D.right_eq (i := j) r]
  exact D.low.2.2.trans_lt (D.after j r)

theorem within : Icc D.lo D.hi ⊆ W.kept := fun _ h =>
  ⟨Icc_subset_Icc D.low.1 D.high.2.2 h,Icc_subset_Icc D.low.2.1.le D.high.2.1.le h⟩

theorem exterior_mem {x : ℝ} (hx : x ∈ Icc D.lo D.hi) : f x ∈ exterior B := by
  apply mem_exterior.mpr
  intro i h
  have mem := (D.within hx).1
  obtain ⟨t,ht,e⟩ := (D.hole i).subset ⟨h,mem_image_of_mem f mem⟩
  have ta := Icc_subset_Icc (D.start i).le (D.stop i).le (Ioo_subset_Icc_self ht)
  obtain rfl := D.inj ta mem e
  rcases i.property.1 with c|d
  · exact ht.2.not_ge ((D.left_eq (i := i) c).symm.le.trans hx.1)
  exact ht.1.not_ge (hx.2.trans (D.right_eq (i := i) d).le)

theorem retained_eq : W.retained f B = f '' Icc D.lo D.hi := by
  ext y
  constructor
  · rintro ⟨hy,x,hx,rfl⟩
    refine ⟨x,⟨?_,?_⟩,rfl⟩
    · unfold lo
      split
      · rename_i h
        let i : W.sites := ⟨W.c,h⟩
        by_contra! k
        have hit : x ∈ Ioo (D.lower i) (D.upper i) := ⟨(D.left i).trans_le hx.2.1,k⟩
        exact mem_exterior.mp hy i ((D.hole i).symm.subset (mem_image_of_mem f hit)).1
      exact hx.1.1
    · unfold hi
      split
      · rename_i h
        let i : W.sites := ⟨W.d,h⟩
        by_contra! k
        have hit : x ∈ Ioo (D.lower i) (D.upper i) := ⟨k,hx.2.2.trans_lt (D.right i)⟩
        exact mem_exterior.mp hy i ((D.hole i).symm.subset (mem_image_of_mem f hit)).1
      exact hx.1.2
  · rintro ⟨x,hx,rfl⟩
    exact ⟨D.exterior_mem hx,mem_image_of_mem f (D.within hx)⟩

end Intervals
end
end Quadrisecants.EndCollar
