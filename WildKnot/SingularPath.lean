module

public import WildKnot.SingularOrdinary
public import WildKnot.PathBarTriangle

@[expose] public section

/-!
# Low-dimensional singular simplices in path coordinates

The one-vertex simplex is a point, the two-vertex simplex a unit interval,
and the three-vertex simplex the triangular region used by PathBar.
We identify every relevant face as a parametrized map, so the comparisons
preserve arbitrary restrictions on the images of simplices.
-/

open Set NNReal unitInterval

namespace WildKnot.Singular
noncomputable section
namespace PathModel

abbrev Δ (n : ℕ) := ↥(slice n)
abbrev S (X : Type) [TopologicalSpace X] (n : ℕ) := C(Δ n,X)

def vertex (n : ℕ) : Δ (n+1) := ⟨Pi.single 0 1,by simp [slice,mass,Pi.single_apply]⟩

theorem mass_real {n : ℕ} (u : Δ n) : ∑ i, (u.val i : ℝ) = 1 := by
  have h := congrArg (NNReal.toReal) (show mass u.val = 1 from u.property)
  simpa [mass] using h

theorem unique_vertex (u : Δ 1) : u = vertex 0 := by
  apply Subtype.ext
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  have hu := mass_real u
  simp only [Fin.sum_univ_one] at hu
  apply NNReal.eq
  simp [vertex,hi,hu]

def interval : I ≃ₜ Δ 2 where
  toFun t := ⟨![⟨1-t.val,sub_nonneg.mpr t.property.2⟩,⟨t.val,t.property.1⟩],by
    change mass _ = 1
    apply NNReal.eq
    rw [mass,Fin.sum_univ_two]
    exact sub_add_cancel 1 t.val⟩
  invFun u := ⟨u.val 1,(u.val 1).coe_nonneg,by
    have hu := mass_real u
    rw [Fin.sum_univ_two] at hu
    linarith [(u.val 0).coe_nonneg]⟩
  left_inv _ := rfl
  right_inv u := by
    have hu := mass_real u
    rw [Fin.sum_univ_two] at hu
    apply Subtype.ext
    funext i
    apply NNReal.eq
    fin_cases i
    · change 1 - (u.val 1 : ℝ) = (u.val 0 : ℝ)
      linarith
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := Continuous.subtype_mk
    (NNReal.continuous_coe.comp ((continuous_apply 1).comp continuous_subtypeVal)) _

def triangle : PathBar.Δ ≃ₜ Δ 3 where
  toFun z := ⟨![⟨1-z.val.1,sub_nonneg.mpr z.property.2.2⟩,
    ⟨z.val.1-z.val.2,sub_nonneg.mpr z.property.2.1⟩,⟨z.val.2,z.property.1⟩],by
      change mass _ = 1
      apply NNReal.eq
      rw [mass,Fin.sum_univ_succ,Fin.sum_univ_two]
      change 1-z.val.1 + (z.val.1-z.val.2 + z.val.2) = 1
      ring⟩
  invFun u := ⟨((u.val 1 : ℝ) + (u.val 2 : ℝ),u.val 2),by
    have hu := mass_real u
    simp [Fin.sum_univ_succ] at hu
    exact ⟨(u.val 2).coe_nonneg,le_add_of_nonneg_left (u.val 1).coe_nonneg,
      by dsimp;linarith [(u.val 0).coe_nonneg]⟩⟩
  left_inv z := by
    apply Subtype.ext
    exact Prod.ext (sub_add_cancel z.val.1 z.val.2) rfl
  right_inv u := by
    have hu := mass_real u
    simp [Fin.sum_univ_succ] at hu
    apply Subtype.ext
    funext i
    apply NNReal.eq
    fin_cases i
    · change 1 - ((u.val 1 : ℝ)+(u.val 2 : ℝ)) = (u.val 0 : ℝ)
      linarith
    · exact add_sub_cancel_right _ _
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    have h (i : Fin 3) : Continuous fun u : Δ 3 => (u.val i : ℝ) :=
      NNReal.continuous_coe.comp ((continuous_apply i).comp continuous_subtypeVal)
    exact Continuous.subtype_mk (((h 1).add (h 2)).prodMk (h 2)) _

theorem face_edge₀ : faceMap (0 : Fin 2) (vertex 0) = interval 1 := by
  apply Subtype.ext
  funext i
  apply NNReal.eq
  fin_cases i
  · exact (sub_self (1:ℝ)).symm
  · rfl

theorem face_edge₁ : faceMap (1 : Fin 2) (vertex 0) = interval 0 := by
  apply Subtype.ext
  funext i
  apply NNReal.eq
  fin_cases i
  · exact (sub_zero (1:ℝ)).symm
  · rfl

theorem face_triangle₀ (t : I) :
    faceMap (0 : Fin 3) (interval t) = triangle (PathBar.Triangle.e₁₂ t) := by
  apply Subtype.ext
  funext i
  apply NNReal.eq
  fin_cases i
  · exact (sub_self (1:ℝ)).symm
  · rfl
  · rfl

theorem face_triangle₁ (t : I) :
    faceMap (1 : Fin 3) (interval t) = triangle (PathBar.Triangle.e₀₂ t) := by
  apply Subtype.ext
  funext i
  apply NNReal.eq
  fin_cases i
  · rfl
  · exact (sub_self t.val).symm
  · rfl

theorem face_triangle₂ (t : I) :
    faceMap (2 : Fin 3) (interval t) = triangle (PathBar.Triangle.e₀₁ t) := by
  apply Subtype.ext
  funext i
  apply NNReal.eq
  fin_cases i
  · rfl
  · exact (sub_zero t.val).symm
  · rfl

variable {X : Type} [TopologicalSpace X] {n : ℕ}

def face (φ : S X (n+1)) (i : Fin (n+1)) : S X n := φ.comp (faceMap i)

def point : S X 1 ≃ X where
  toFun f := f (vertex 0)
  invFun x := ContinuousMap.const _ x
  left_inv f := by
    ext u
    exact congrArg f (unique_vertex u).symm
  right_inv _ := rfl

def edge : S X 2 ≃ PathBar.Arrow X where
  toFun f := ⟨f (interval 0),f (interval 1),⟨f.comp interval.toContinuousMap,rfl,rfl⟩⟩
  invFun a := a.p.toContinuousMap.comp interval.symm.toContinuousMap
  left_inv f := by
    ext p
    exact congrArg f (interval.apply_symm_apply p)
  right_inv a := by
    have he : ∀ x y : PathBar.Arrow X, (∀ t, x.p t = y.p t) → x = y := by
      rintro ⟨x,y,p⟩ ⟨x',y',p'⟩ h
      change ∀ t, p t = p' t at h
      have hx : x = x' := p.source.symm.trans ((h 0).trans p'.source)
      have hy : y = y' := p.target.symm.trans ((h 1).trans p'.target)
      subst x' y'
      rw [show p = p' by ext;exact h _]
    exact he _ _ fun t => congrArg a.p (interval.symm_apply_apply t)

def simplex : S X 3 ≃ C(PathBar.Δ,X) where
  toFun φ := φ.comp triangle.toContinuousMap
  invFun τ := τ.comp triangle.symm.toContinuousMap
  left_inv φ := by ext p; exact congrArg φ (triangle.apply_symm_apply p)
  right_inv τ := by ext p; exact congrArg τ (triangle.symm_apply_apply p)

theorem target (φ : S X 2) : point (face φ 0) = (edge φ).finish := congrArg φ face_edge₀
theorem source (φ : S X 2) : point (face φ 1) = (edge φ).start := congrArg φ face_edge₁

theorem side₀ (φ : S X 3) (t : I) :
    (edge (face φ 0)).p t = PathBar.Triangle.q (simplex φ) t :=
  congrArg φ (face_triangle₀ t)
theorem side₁ (φ : S X 3) (t : I) :
    (edge (face φ 1)).p t = PathBar.Triangle.u (simplex φ) t :=
  congrArg φ (face_triangle₁ t)
theorem side₂ (φ : S X 3) (t : I) :
    (edge (face φ 2)).p t = PathBar.Triangle.p (simplex φ) t :=
  congrArg φ (face_triangle₂ t)

theorem edge_range (φ : S X 2) : range (edge φ).p = range φ :=
  by change range (φ ∘ interval) = _; rw [Set.range_comp,interval.surjective.range_eq,image_univ]

theorem simplex_range (φ : S X 3) : range (simplex φ) = range φ :=
  by change range (φ ∘ triangle) = _; rw [Set.range_comp,triangle.surjective.range_eq,image_univ]

end PathModel
end
end WildKnot.Singular
