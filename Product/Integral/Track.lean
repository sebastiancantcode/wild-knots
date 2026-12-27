module

public import Product.Integral.Chains
public import Product.Spatial
public import Simple.Motion

@[expose] public section

/-!
# Open complement of a compact isotopy track

Time is extended constantly past both endpoints. The initial collar
is an open product with a time interval strictly to the left of zero.
-/

namespace WildKnot.Integral
open Set Topology unitInterval
open WildKnot.Track (clip clip_cont advance advance_cont advance_inside advance_collar escape)
noncomputable section

variable {N Z : Type} [TopologicalSpace N] [CompactSpace N]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def track (f : C(I,C(N,Z))) : Set (ℝ × Z) :=
  {p | p.1 ∈ Ioo (-2 : ℝ) 3 ∧ p.2 ∉ range (f (clip p.1))}

def collar (f : C(I,C(N,Z))) : Set (ℝ × Z) :=
  track f ∩ {p | p.1 < -1/2}

omit [NormedSpace ℝ Z] in
theorem track_open (f : C(I,C(N,Z))) : IsOpen (track f) := by
  let g (p : I × N) : I × Z := (p.1, f p.1 p.2)
  let t (p : ℝ × Z) : I × Z := (clip p.1,p.2)
  have cg : Continuous g := by unfold g; fun_prop
  have ct : Continuous t := (clip_cont.comp continuous_fst).prodMk continuous_snd
  have eq : track f = (Prod.fst ⁻¹' Ioo (-2 : ℝ) 3) ∩ t ⁻¹' (range g)ᶜ := by
    ext p
    apply and_congr_right
    intro _
    apply not_congr
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨(clip p.1,z), Prod.ext rfl hz⟩
    · rintro ⟨⟨s,z⟩,h⟩
      have e : s = clip p.1 := congrArg Prod.fst h
      subst s
      exact ⟨z,congrArg Prod.snd h⟩
  rw [eq]
  exact (isOpen_Ioo.preimage continuous_fst).inter
    ((isCompact_range cg).isClosed.isOpen_compl.preimage ct)

omit [NormedSpace ℝ Z] in
theorem collar_open (f : C(I,C(N,Z))) : IsOpen (collar f) :=
  (track_open f).inter (isOpen_lt continuous_fst continuous_const)

namespace Slide

def motion (D : C((I × I) × Z,Z)) : C(ℝ × ℝ × Z,ℝ × Z) where
  toFun p :=
    let u := advance false p.1 p.2.1
    (u,D ((clip p.2.1,clip u),p.2.2) + p.2.2)
  continuous_toFun := by
    have c : Continuous (fun p : ℝ × ℝ × Z => advance false p.1 p.2.1) :=
      (advance_cont false).comp (continuous_fst.prodMk continuous_snd.fst)
    dsimp only
    fun_prop

omit [NormedSpace ℝ Z] [CompactSpace N] in
theorem backward {f : C(I,C(N,Z))} {D : C((I × I) × Z,Z)}
    (onK : ∀ t u z, D ((t,u),f t z) = f u z - f t z)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {p : ℝ × Z}
    (hp : motion D (s,p) ∈ track f) : p ∈ track f := by
  refine ⟨advance_inside false hs hp.1, ?_⟩
  rintro ⟨z,hz⟩
  apply hp.2
  refine ⟨z,?_⟩
  change f (clip (advance false s p.1)) z =
    D ((clip p.1,clip (advance false s p.1)),p.2) + p.2
  rw [← hz,onK,sub_add_cancel]

omit [NormedSpace ℝ Z] in
theorem bound {D : C((I × I) × Z,Z)} {r : ℝ} (hD : ∀ y, ‖D y‖ ≤ r)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : ℝ × Z) :
    ‖motion D (s,p) - p‖ < max 5 (r+1) := by
  rw [Prod.norm_def,max_lt_iff]
  constructor
  · apply lt_of_lt_of_le _ (le_max_left _ _)
    change ‖p.1 + s * 4 * (clip (p.1 + 2)).val - p.1‖ < 5
    rw [add_sub_cancel_left,Real.norm_eq_abs,abs_of_nonneg
      (mul_nonneg (by linarith [hs.1]) (clip (p.1+2)).2.1)]
    exact (mul_le_of_le_one_right (by linarith [hs.1] : 0 ≤ s * 4)
      (clip (p.1+2)).2.2).trans_lt (by linarith [hs.2])
  · apply lt_of_lt_of_le _ (le_max_right _ _)
    change ‖D ((clip p.1,clip (advance false s p.1)),p.2) + p.2 - p.2‖ < r+1
    rw [add_sub_cancel_right]
    exact (hD _).trans_lt (lt_add_one _)

end Slide
end
end WildKnot.Integral
