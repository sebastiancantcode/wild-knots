module

public import WildKnot.PathBarTriangle
public import WildKnot.PathBarClasp

@[expose] public section

/-!
# Height functions on singular triangles

Lift the phase along the straight segments from the first vertex.
The covering homotopy theorem gives a continuous height on the whole
triangle with any prescribed lift at the first vertex.
-/

namespace WildKnot.PathBar
open unitInterval
noncomputable section

theorem triangle_compact : CompactSpace Δ :=
  Triangle.onto.compactSpace Triangle.collapse.continuous

def Triangle.radial : C(I × Δ, Δ) where
  toFun p :=
    ⟨(p.1.val * p.2.val.1,p.1.val * p.2.val.2),
      mul_nonneg p.1.property.1 p.2.property.1,
      mul_le_mul_of_nonneg_left p.2.property.2.1 p.1.property.1,
      (mul_le_of_le_one_right p.1.property.1 p.2.property.2.2).trans p.1.property.2⟩
  continuous_toFun := by fun_prop

@[simp] theorem Triangle.radial_zero (x : Δ) : radial (0,x) = e₀₁ 0 :=
  Subtype.ext (by simp [radial,e₀₁])

@[simp] theorem Triangle.radial_one (x : Δ) : radial (1,x) = x :=
  Subtype.ext (by simp [radial])

@[simp] theorem Triangle.radial_vertex (t : I) : radial (t,e₀₁ 0) = e₀₁ 0 :=
  Subtype.ext (by simp [radial,e₀₁])

theorem triangle_lift (f : C(Δ,Angle)) (s : ℝ) (h : (s : Angle) = f (Triangle.e₀₁ 0)) :
    ∃ g : C(Δ,ℝ), (∀ x, (g x : Angle) = f x) ∧ g (Triangle.e₀₁ 0) = s := by
  let c := AddCircle.isCoveringMap_coe (1 : ℝ)
  let F := f.comp Triangle.radial
  let b := ContinuousMap.const Δ s
  have h₀ (x : Δ) : F (0,x) = (b x : Angle) := by simp [F,b,h]
  let L := c.liftHomotopy F b h₀
  have lifts (t : I) (x : Δ) : (L (t,x) : Angle) = F (t,x) :=
    congrFun (c.liftHomotopy_lifts F b h₀) (t,x)
  refine ⟨⟨fun x => L (1,x),L.continuous.comp (continuous_const.prodMk continuous_id)⟩,?_,?_⟩
  · intro x
    exact (lifts 1 x).trans (congrArg f (Triangle.radial_one x))
  · let v := Triangle.e₀₁ 0
    have hc : Continuous (fun t => L (t,v)) := L.continuous.comp (continuous_id.prodMk continuous_const)
    refine (c.const_of_comp hc ?_ 1 0).trans (c.liftHomotopy_zero F b h₀ v)
    intro t u
    rw [lifts,lifts]
    simp [F,v]

theorem triangle_min (g : C(Δ,ℝ)) : ∃ x : Δ, ∀ y : Δ, g x ≤ g y := by
  let := triangle_compact
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (
    ⟨Triangle.e₀₁ 0,Set.mem_univ _⟩) g.continuous.continuousOn
  exact ⟨x,fun _ => hx (Set.mem_univ _)⟩

end
end WildKnot.PathBar
