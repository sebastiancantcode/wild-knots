import Quadrisecants.CutLabelsAction
import Mathlib.GroupTheory.Index

/-!
# Finite index and the vertex retraction

A group of vertex symmetries permutes a finite set of cosets. The
stabilizer of one such coset is the intersection with a conjugate of
the label subgroup. A retraction onto the vertex group then gives
finite generation.
-/

namespace Quadrisecants.CutLabels
open Projective MulAction
noncomputable section

variable {G H : Type*} [Group G] [Group H]

/-- A nonempty finite invariant set of left cosets gives a conjugate
of J whose intersection with W has finite index in W. -/
theorem finite_index {J : Subgroup H} (W : Subgroup H)
    {s : Finset (H ⧸ J)} (hs : s.Nonempty)
    (inv : ∀ w : W, ∀ x ∈ s, w • x ∈ s) :
    ∃ x : H, (J.map (MulAut.conj x).toMonoidHom).IsFiniteRelIndex W := by
  obtain ⟨a, ha⟩ := hs
  have fin : (orbit W a).Finite := by
    apply s.finite_toSet.subset
    rintro _ ⟨w, rfl⟩
    exact inv w a ha
  have fi : (stabilizer W a).FiniteIndex := by
    let _ : Finite (orbit W a) := fin
    exact Subgroup.finiteIndex_iff_finite_quotient.mpr
      (Finite.of_equiv (orbit W a) (orbitEquivQuotientStabilizer W a))
  refine ⟨a.out, ?_⟩
  have e : a.out • ((1 : H) : H ⧸ J) = a := by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one, QuotientGroup.out_eq']
  have he := stabilizer_smul_eq_stabilizer_map_conj a.out ((1 : H) : H ⧸ J)
  rw [e, stabilizer_quotient] at he
  rwa [← he, Subgroup.isFiniteRelIndex_iff_finiteIndex, stabilizer_subgroupOf]

theorem fg_image {J : Subgroup H} (hj : J.FG) (f : H →* G) : (J.map f).FG := by
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff _).mp hj
  exact (Subgroup.fg_iff _).mpr ⟨_, (f.map_closure s).symm, hs.image f⟩

/-- Adjoin one representative for each of finitely many cosets. -/
theorem fg_extension {J : Subgroup H} (hj : J.FG) [J.FiniteIndex] : Group.FG H := by
  let rep : H ⧸ J → H := Quotient.out
  obtain ⟨s, e, hs⟩ := (Subgroup.fg_iff _).mp hj
  let L := Subgroup.closure (s ∪ Set.range rep)
  have sub : J ≤ L := e ▸ Subgroup.closure_mono Set.subset_union_left
  refine Group.fg_iff.mpr ⟨s ∪ Set.range rep, top_unique ?_, hs.union (Set.finite_range _)⟩
  intro x _
  have h1 : rep x ∈ L := Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)
  have h2 : (rep x)⁻¹ * x ∈ J := QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : H ⧸ J))
  simpa only [mul_inv_cancel_left] using L.mul_mem h1 (sub h2)

/-- Retraction enlarges the intersection with W to a finitely generated
subgroup of W still having finite index. -/
theorem retract_fg {J W : Subgroup H} (hj : J.FG) (hi : J.IsFiniteRelIndex W)
    (r : H →* W) (hr : ∀ w : W, r w = w) : W.FG := by
  have sub : J.subgroupOf W ≤ J.map r := fun w hw => ⟨w, hw, hr w⟩
  have : (J.map r).FiniteIndex := Subgroup.finiteIndex_of_le sub
  exact fg_extension (fg_image hj r)

variable {φ : G →* H} {z : G → G →₀ MonoidAlgebra ℚ H}

/-- It suffices that every element of W have a representative fixing v.
For a descended affine action this is exactly the stabilizer condition. -/
theorem vertex_finite_index (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g)
    (S : Finset G) (v : G →₀ MonoidAlgebra ℚ H) (W : Subgroup H)
    (fixes : ∀ w : W, ∃ g, φ g = w ∧ rho φ g • v + D z S g = v) :
    ∃ x : H, ((subgroup φ (labels z S)).map (MulAut.conj x).toMonoidHom).IsFiniteRelIndex W := by
  apply finite_index W (vertex_support φ (subgroup φ (labels z S)) v)
  intro w x hx
  obtain ⟨g, hg, fixed⟩ := fixes w
  change (w : H) • x ∈ _
  rw [← hg]
  exact (stabilizes_support h S g v fixed x).mpr hx

theorem vertex_fg (h : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g)
    (S : Finset G) (v : G →₀ MonoidAlgebra ℚ H) (W : Subgroup H)
    (fixes : ∀ w : W, ∃ g, φ g = w ∧ rho φ g • v + D z S g = v)
    (r : H →* W) (hr : ∀ w : W, r w = w) : W.FG := by
  obtain ⟨x, hi⟩ := vertex_finite_index h S v W fixes
  exact retract_fg (fg_image (subgroup_fg φ _) _) hi r hr

end
end Quadrisecants.CutLabels
