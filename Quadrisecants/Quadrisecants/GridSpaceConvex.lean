import Quadrisecants.GridSpaceDegree
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Convex.PathConnected

/-! Outside a convex set, a ray away from any reference point in the set
stays outside. The value of a finite filling along that ray vanishes
because the ray eventually leaves its compact support. -/
namespace Quadrisecants.LiftedSplit.Grid
open Set Metric
noncomputable section

variable {U A : Set Space} {x : Space}

theorem ray_away (cv : Convex ℝ U) (hx : x ∉ U) (hk : IsCompact A) :
    ∃ L : Set Space, IsPreconnected L ∧ x ∈ L ∧ L ⊆ Uᶜ ∧ ∃ y ∈ L, y ∉ A := by
  obtain ⟨p,hp,inside⟩ : ∃ p : Space, x ≠ p ∧ (U.Nonempty → p ∈ U) := by
    by_cases ne : U.Nonempty
    · obtain ⟨p,hp⟩ := ne
      exact ⟨p,fun e => hx (e.symm ▸ hp),fun _ => hp⟩
    · obtain ⟨p,hp⟩ := exists_ne x
      exact ⟨p,hp.symm,fun h => (ne h).elim⟩
  let f : ℝ →ᵃ[ℝ] Space := AffineMap.lineMap x p
  have cf : Continuous f := by
    change Continuous (fun t : ℝ => AffineMap.lineMap x p t)
    simp only [AffineMap.lineMap_apply_module']
    fun_prop
  have e₀ : f 0 = x := AffineMap.lineMap_apply_zero _ _
  have e₁ : f 1 = p := AffineMap.lineMap_apply_one _ _
  refine ⟨f '' Iic 0,isPreconnected_Iic.image f cf.continuousOn,⟨0,mem_Iic.mpr le_rfl,e₀⟩,?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩ hu
    have h₁ : (1:ℝ) ∈ f ⁻¹' U := show f 1 ∈ U from e₁.symm ▸ inside ⟨_,hu⟩
    have h : (0:ℝ) ∈ f ⁻¹' U :=
      (cv.affine_preimage f).isPreconnected.Icc_subset hu h₁ ⟨ht,zero_le_one⟩
    exact hx (e₀ ▸ (show f 0 ∈ U from h))
  · obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall x).mp hk.isBounded
    obtain ⟨t,ht,h⟩ := exists_pos_lt_mul (dist_pos.mpr hp) R
    refine ⟨f (-t),⟨-t,neg_nonpos.mpr ht.le,rfl⟩,fun e => h.not_ge ?_⟩
    have d := mem_closedBall.mp (hR e)
    change dist (AffineMap.lineMap x p (-t)) x ≤ R at d
    rwa [dist_lineMap_left,norm_neg,Real.norm_of_nonneg ht.le] at d

theorem SupportedIn.fill_of_convex {n : ℕ} {M : Type*} [AddCommGroup M] {v : Cube →₀ M}
    (h : SupportedIn (faceCell n) U (boundaryOver ℤ v)) (cv : Convex ℝ U) :
    SupportedIn (cell n) U v := by
  intro p hp x hx
  by_contra out
  obtain ⟨L,pc,hL,s,y,hy,miss⟩ := ray_away cv out (compact_chainSupport (cell_compact n) v)
  have h' := supported_faces_iff.mp (h.mono (show U ⊆ Lᶜ from fun _ hu hl => s hl hu))
  have eq : v p = v (locate n y) :=
    cubes_eq_of_preconnected h' pc ⟨x,hx,hL⟩ ⟨y,mem_locate n y,hy⟩
  exact miss (mem_iUnion₂.mpr ⟨_,Finsupp.mem_support_iff.mpr (eq ▸ hp),mem_locate n y⟩)

theorem Dyadic.convex_two {C : GridComplex} (d : Dyadic C) (cv : Convex ℝ U) :
    Subsingleton (C.two.groups.H U) := by
  have zero (w : C.two.groups.H Uᶜᶜ) : w = 0 := by
    apply ((d.value_spec w).zero_iff d).mpr
    obtain ⟨_,_,v,_,hv⟩ := d.value_spec w
    obtain ⟨n,_,hr⟩ := hv.exists
    have s := hr.support
    rw [compl_compl] at s
    have van : SupportedIn (cell n) Uᶜᶜ (v n) := by
      rw [compl_compl]
      exact s.fill_of_convex cv
    exact funext (hr.eq_zero_iff.mpr van)
  rw [compl_compl] at zero
  exact ⟨fun a b => (zero a).trans (zero b).symm⟩

end
end Quadrisecants.LiftedSplit.Grid
