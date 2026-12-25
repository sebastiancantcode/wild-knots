module

public import WildKnot.CutComparisonPathHeight

@[expose] public section

/-!
# Subdivision and the prism preserve the energy filtration

A single affine term preserves the lower bound by transport of the
minimum. Cancellations in any finite rational sum only increase the bound.
-/

namespace WildKnot.Energy.Adaptive
noncomputable section
open Set HahnSeries
open WildKnot.Singular
open WildKnot.Singular.PathModel

variable {X : Type} [TopologicalSpace X] {p : C(X,Target)} (r : ℕ) {m n : ℕ}

theorem good_rat {ι : Type} {s : ℝ} {w : ι → ℝ} {P : ι → Prop}
    {x : ι →₀ Coeff} (q : ℚ) (h : Good s w P x) : Good s w P (q • x) := by
  intro i hi
  rw [Finsupp.smul_apply,← C_mul_eq_smul] at hi ⊢
  have hn : x i ≠ 0 := fun h => hi (by rw [h,mul_zero])
  have hq : C q ≠ (0:Coeff) := fun h => hi (by rw [h,zero_mul])
  rw [order_mul hq hn,order_C,zero_add]
  exact h i hn

theorem good_act (P : Profile p m) (Q : Profile p n) (φ : S X (m+1))
    (q : Param (m+1) (n+1)) :
    Good (P.lo φ * r) (fun ψ => Q.lo ψ * r) (fun ψ => range ψ ⊆ range φ)
      (Pullback.act p PathBar.angleRoutes (character r) q (Pullback.basis φ)) := by
  rw [Pullback.act_basis]
  refine Good.mul ?_ ?_
  · exact range_comp_subset_range (affine q) φ
  let a := (segment (vertex m) (affine q (vertex n))).map φ.continuous
  change P.lo φ * r ≤ Q.lo (φ.comp (affine q)) * r +
      ((PathBar.Total.transport p PathBar.angleRoutes (character r) a).order : ℝ)
  rw [transport_order,← add_mul]
  exact mul_le_mul_of_nonneg_right (minimum_shift P Q φ (affine q)) (Nat.cast_nonneg r)

theorem good_realize (P : Profile p m) (Q : Profile p n) (φ : S X (m+1))
    (A : Affine.C (m+1) (n+1)) :
    Good (P.lo φ * r) (fun ψ => Q.lo ψ * r) (fun ψ => range ψ ⊆ range φ)
      (Pullback.realize p PathBar.angleRoutes (character r) A (Pullback.basis φ)) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [Good]
  | add a b ha hb => rw [map_add,LinearMap.add_apply]; exact ha.add hb
  | single q c =>
    rw [← Finsupp.smul_single_one,map_smul,LinearMap.smul_apply]
    apply good_rat
    rw [show Finsupp.single q 1 = Affine.e q from rfl,Pullback.realize_e]
    exact good_act r P Q φ q

theorem good_arrows {s : ℝ} {U : Set X} {x : Pullback.T X 1}
    (hx : Good s (fun ψ => (line p).lo ψ * r) (fun ψ => range ψ ⊆ U) x) :
    Good s (wt₁ p r) (fun a => range a.p ⊆ U) (Pullback.arrows x) := by
  intro a
  obtain ⟨φ,rfl⟩ := edge.surjective a
  simp only [Pullback.arrows,relabel,edge_range]
  exact hx φ

theorem good_triangles {s : ℝ} {U : Set X} {x : Pullback.T X 2}
    (hx : Good s (fun ψ => (sheet p).lo ψ * r) (fun ψ => range ψ ⊆ U) x) :
    Good s (wt₂ p r) (fun a => range a ⊆ U) (Pullback.triangles x) := by
  intro a
  obtain ⟨φ,rfl⟩ := simplex.surjective a
  simp only [Pullback.triangles,relabel,simplex_range]
  exact hx φ

variable (p)

theorem sd₁_good (e : PathBar.Arrow X) :
    Good (wt₁ p r e) (wt₁ p r) (fun a => range a.p ⊆ range e.p)
      (sd₁ p r (Finsupp.single e 1)) := by
  obtain ⟨φ,rfl⟩ := edge.surjective e
  rw [show Finsupp.single (edge φ) 1 = Pullback.arrows (Pullback.basis φ) from
    (Pullback.arrows_basis φ).symm,sd₁_apply,edge_range]
  exact good_arrows r (good_realize r (line p) (line p) φ (Affine.sd 2))

theorem sd₂_good (f : C(PathBar.Δ,X)) :
    Good (wt₂ p r f) (wt₂ p r) (fun a => range a ⊆ range f)
      (sd₂ p r (Finsupp.single f 1)) := by
  obtain ⟨φ,rfl⟩ := simplex.surjective f
  rw [show Finsupp.single (simplex φ) 1 = Pullback.triangles (Pullback.basis φ) from
    (Pullback.triangles_basis φ).symm,sd₂_apply,simplex_range]
  exact good_triangles r (good_realize r (sheet p) (sheet p) φ (Affine.sd 3))

theorem H₁_good (e : PathBar.Arrow X) :
    Good (wt₁ p r e) (wt₂ p r) (fun a => range a ⊆ range e.p)
      (H₁ p r (Finsupp.single e 1)) := by
  obtain ⟨φ,rfl⟩ := edge.surjective e
  rw [show Finsupp.single (edge φ) 1 = Pullback.arrows (Pullback.basis φ) from
    (Pullback.arrows_basis φ).symm,H₁_apply,edge_range]
  exact good_triangles r (good_realize r (line p) (sheet p) φ (Affine.hom 2))

end
end WildKnot.Energy.Adaptive
