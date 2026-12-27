module

public import Product.MLinear
public import WildKnot.GraphPartIncl
public import WildKnot.EnergyRestriction

@[expose] public section

namespace WildKnot.Multiplicity
open PathBar PathBar.Total Energy Energy.Compression Chains Set
noncomputable section

/-- If the degree-one homotopy identity holds on each edge up to a chain
supported on the subcomplex, then that subcomplex surjects on first homology. -/
theorem compress {D : Cells} (U : D.Part) {s : ℝ}
    (H : Operator D.w₁ D.w₂ s) (K : Operator D.w₀ D.w₁ s)
    (he : ∀ i, atom D.w₁ i -
      (D.d₂.linear (H.linear (atom D.w₁ i)) + K.linear (D.d₁.linear (atom D.w₁ i)))
      ∈ supported D.w₁ U.S₁) :
    Function.Surjective U.toAll.induced := by
  intro z
  obtain ⟨x,hx,rfl⟩ := D.all.complex.represent z
  let L := (supported D.w₁ U.S₁ᶜ).subtype.comp (keep D.w₁ U.S₁ᶜ)
  let R := D.d₂.linear.comp H.linear + K.linear.comp D.d₁.linear
  have hl (y : space D.w₁) (t : ℝ) (hy : coordinates D.w₁ y ∈ filtration D.w₁ t) :
      coordinates D.w₁ (L y) ∈ filtration D.w₁ (t+0) := by
    rw [add_zero]
    exact keep_weight _ _ y hy
  have h : L x.val = (L.comp R) x.val := by
    refine agree_on_support L (L.comp R) (a := 0) (b := s) hl ?_ ?_ x.val x.property
    · intro y t hy
      rw [LinearMap.comp_apply,← add_zero (t+s)]
      apply hl
      simp only [R,LinearMap.add_apply,LinearMap.comp_apply,map_add,Operator.coordinates_linear]
      apply (filtration _ _).add_mem
      · simpa only [add_zero] using D.d₂.shift _ _ (H.shift _ _ hy)
      · simpa only [add_zero] using K.shift _ _ (D.d₁.shift _ _ hy)
    · intro i _
      rw [LinearMap.comp_apply L R,← sub_eq_zero,← map_sub]
      apply Subtype.ext
      funext j
      change U.S₁ᶜ.indicator (atom D.w₁ i - R (atom D.w₁ i)).val j = 0
      by_cases hj : j ∈ U.S₁ᶜ
      · rw [Set.indicator_of_mem hj]
        exact he i j hj
      · exact Set.indicator_of_notMem hj _
  have h₀ : D.d₁.linear x.val = 0 := congrArg Subtype.val hx
  simp only [R,LinearMap.add_apply,LinearMap.comp_apply,h₀,map_zero,add_zero] at h
  let y := x.val - D.d₂.linear (H.linear x.val)
  have hy : y ∈ supported D.w₁ U.S₁ := by
    have hh : L y = 0 := by rw [show y = _ from rfl,map_sub,h,sub_self]
    intro i hi
    have hu := congrFun (congrArg Subtype.val hh) i
    change U.S₁ᶜ.indicator y.val i = 0 at hu
    rw [Set.indicator_of_mem (show i ∈ U.S₁ᶜ from hi)] at hu
    exact hu
  have hcy : U.complex.d₁ ⟨y,hy⟩ = 0 :=
    Subtype.ext (show D.d₁.linear y = 0 by rw [show y = _ from rfl,map_sub,h₀,D.square,sub_zero])
  refine ⟨U.complex.cls ⟨y,hy⟩ hcy,?_⟩
  erw [MV.Map.induced_cls]
  symm
  apply (D.all.complex.cls_eq _ _).mpr
  refine ⟨Shift.allMap H x, Subtype.ext ?_⟩
  change D.d₂.linear (H.linear x.val) = x.val - (x.val - D.d₂.linear (H.linear x.val))
  rw [sub_sub_cancel]

theorem left {D E : Cells} (A : MV.Map D.all.complex E.all.complex)
    (B : MV.Map E.all.complex D.all.complex)
    (V : Operator D.w₁ E.w₁ 0) (W : Operator E.w₁ D.w₁ 0)
    (ha : A.f₁ = Shift.allMap V) (hb : B.f₁ = Shift.allMap W)
    (he : ∀ i, W.linear (V.linear (atom D.w₁ i)) = atom D.w₁ i) :
    Function.LeftInverse B.induced A.induced := by
  intro z
  obtain ⟨x,hx,rfl⟩ := D.all.complex.represent z
  rw [MV.Map.induced_cls,MV.Map.induced_cls]
  apply congrArg (Submodule.Quotient.mk (p := D.all.complex.boundaries))
  apply Subtype.ext
  change B.f₁ (A.f₁ x) = x
  rw [ha,hb]
  apply Subtype.ext
  refine agree_on_support (W.linear.comp V.linear) LinearMap.id
    (a := 0) (b := 0) ?_ ?_ (fun i _ => he i) x.val x.property
  · intro y t hy
    simp only [LinearMap.comp_apply,Operator.coordinates_linear]
    simpa only [add_zero] using W.shift _ _ (V.shift _ _ hy)
  · intro y t hy
    rw [add_zero]
    exact hy

end
end WildKnot.Multiplicity
