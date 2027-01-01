import Quadrisecants.FaceDescent
import Quadrisecants.BoxLift
import Quadrisecants.ExteriorLift

/-!
# A common argument on the first path and the enclosing boundary

The only rectangles used have either equal images at the two ends
of the first path, or both images in the exterior set K. They can
have arbitrary intersections in their interiors.
-/

namespace Quadrisecants.Face

open Set NormedSpace

variable {S : Type*} [TopologicalSpace S] [T2Space S] {K : Set S}
  {σ : S → ℂ} {α : ℝ → S} {β : ℝ → ℂ} {a b u v : ℝ}

noncomputable def phase (σ : S → ℂ) (β : ℝ → ℂ) (z : S) (t : ℝ) : ℂ :=
  NormedSpace.normalize (σ z - β t)

def TestBoxes (σ : S → ℂ) (α : ℝ → S) (β : ℝ → ℂ)
    (a b u v : ℝ) (K : Set S) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
    (α x = α y ∨ (α x ∈ K ∧ α y ∈ K)) →
    BoundaryLift (phase σ β ∘ α) x y u v

omit [T2Space S] in
private theorem start_angle (hs : ContinuousOn σ (α '' Icc a b ∪ K))
    (ha : ContinuousOn α (Icc a b))
    (hn : ∀ z ∈ α '' Icc a b ∪ K, σ z ≠ β u ∧ σ z ≠ β v) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc a b) ∧
      ∀ x ∈ Icc a b, Complex.exp (f x * Complex.I) = phase σ β (α x) u / phase σ β (α x) v := by
  have hα (x) (hx : x ∈ Icc a b) : α x ∈ α '' Icc a b ∪ K := .inl ⟨x,hx,rfl⟩
  have c := hs.comp ha (show MapsTo α (Icc a b) (α '' Icc a b ∪ K) from hα)
  have aux (r : ℝ) (ne : ∀ x ∈ Icc a b, σ (α x) ≠ β r) :
      ContinuousOn (fun x => phase σ β (α x) r) (Icc a b) ∧
      ∀ x ∈ Icc a b, ‖phase σ β (α x) r‖ = 1 := by
    have d : ContinuousOn (fun x => σ (α x) - β r) (Icc a b) := c.sub continuousOn_const
    exact ⟨(d.norm.inv₀ fun x hx => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (ne x hx))).smul d,fun x hx => norm_normalize (sub_ne_zero.mpr (ne x hx))⟩
  obtain ⟨cu,nu⟩ := aux u fun x hx => (hn _ (hα x hx)).1
  obtain ⟨cv,nv⟩ := aux v fun x hx => (hn _ (hα x hx)).2
  apply path_lift (cu.div cv fun x hx => norm_ne_zero_iff.mp (by rw [nv x hx]; exact one_ne_zero))
  intro x hx
  change ‖phase σ β (α x) u / phase σ β (α x) v‖ = 1
  rw [norm_div,nu x hx,nv x hx,div_one]

private theorem exponent_sub (x y : ℝ) :
    Complex.exp (((x-y : ℝ) : ℂ) * Complex.I) =
      Complex.exp (x * Complex.I) / Complex.exp (y * Complex.I) := by
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub]

theorem common_angle (hab : a ≤ b) (huv : u ≤ v)
    (hk : IsCompact K) (ha : ContinuousOn α (Icc a b)) (h₀ : α a ∈ K)
    (hb : ContinuousOn β (Icc u v)) (hs : ContinuousOn σ (α '' Icc a b ∪ K))
    (hn : ∀ z ∈ α '' Icc a b ∪ K, σ z ≠ β u ∧ σ z ≠ β v)
    (he : ∀ z ∈ K, ∀ t ∈ Icc u v, σ z ≠ β t)
    (test : TestBoxes σ α β a b u v K) :
    ∃ L : S → ℝ, ContinuousOn L (α '' Icc a b ∪ K) ∧
      ∀ z ∈ α '' Icc a b ∪ K, Complex.exp (L z * Complex.I) = phase σ β z u / phase σ β z v := by
  obtain ⟨f,cf,ef⟩ := start_angle hs ha hn
  have hu := left_mem_Icc.mpr huv
  have hv := right_mem_Icc.mpr huv
  have ha₀ := left_mem_Icc.mpr hab
  obtain ⟨F,cF,eF⟩ := exterior_increment huv hb (hs.mono subset_union_right) he
  have cp (t) (ht : t ∈ Icc u v) : ContinuousOn (fun z => F (z,t)) K :=
    cF.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hz => ⟨hz,ht⟩)
  have ct (z) (hz : z ∈ K) : ContinuousOn (fun t => F (z,t)) (Icc u v) :=
    cF.comp (continuousOn_const.prodMk continuousOn_id) (fun _ ht => ⟨hz,ht⟩)
  let G := fun z => F (z,u) - F (z,v)
  have cG : ContinuousOn G K := (cp u hu).sub (cp v hv)
  have eG (z) (hz : z ∈ K) :
      Complex.exp (G z * Complex.I) = phase σ β z u / phase σ β z v := by
    have nz := norm_ne_zero_iff.mp (show ‖phase σ β z u‖ ≠ 0 by
      rw [phase,norm_normalize (sub_ne_zero.mpr (he z hz u hu))]; exact one_ne_zero)
    unfold G
    rw [exponent_sub,eF z hz u hu,eF z hz v hv]
    change phase σ β z u / phase σ β z u / (phase σ β z v / phase σ β z u) = _
    rw [div_self nz,one_div,inv_div]
  have same (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (hxy : x < y)
      (e : α x = α y) : f x = f y := by
    have hsub := Icc_subset_Icc hx.1 hy.2
    exact (test x hx y hy hxy (.inl e)).eq_ends hxy.le huv (cf.mono hsub)
      (fun t ht => ef t (hsub ht)) (congrArg (phase σ β) e)
  have fib (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (e : α x = α y) : f x = f y := by
    rcases lt_trichotomy x y with h|rfl|h
    · exact same x hx y hy h e
    · rfl
    · exact (same y hy x hx h e.symm).symm
  let g := fun z => G z - (G (α a) - f a)
  have cg : ContinuousOn g K := cG.sub continuousOn_const
  have agree (x) (hx : x ∈ Icc a b) (kx : α x ∈ K) : f x = g (α x) := by
    rcases hx.1.eq_or_lt with rfl | h
    · simp [g]
    have sub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    have e := (test a ha₀ x hx h (.inr ⟨h₀,kx⟩)).increment h.le huv (cf.mono sub)
      (fun t ht => ef t (sub ht)) ((ct _ kx).sub (ct _ h₀)) (by
        intro t ht
        simp only [Pi.sub_apply]
        rw [exponent_sub,eF _ kx t ht,eF _ h₀ t ht,div_div_div_comm]
        rfl)
    dsimp [g,G]
    dsimp at e
    linarith
  obtain ⟨L,cL,el,er⟩ := descend hk ha cf cg fib agree
  refine ⟨L,cL,?_⟩
  rintro z (⟨x,hx,rfl⟩ | hz)
  · rw [el x hx,ef x hx]
  · have e : Complex.exp (G (α a) * Complex.I) = Complex.exp (f a * Complex.I) :=
      (eG _ h₀).trans (ef a ha₀).symm
    rw [er z hz]
    unfold g
    rw [exponent_sub,exponent_sub (G (α a)) (f a),e,div_self (Complex.exp_ne_zero _),div_one,eG z hz]

end Quadrisecants.Face
