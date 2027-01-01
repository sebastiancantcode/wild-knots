import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.LocallyConvex.WithSeminorms

namespace Quadrisecants.Face

open Set Metric

/-- The last hit before a closed interval and the first hit after it
bound an excursion whose interior misses the closed set. -/
theorem first_exit {S : Type*} [TopologicalSpace S] {h : ℝ → S} {K : Set S} {a b x y : ℝ}
    (hc : ContinuousOn h (Icc a b)) (hk : IsClosed K) (ha : h a ∈ K) (hb : h b ∈ K)
    (hax : a < x) (hxy : x ≤ y) (hyb : y < b) (hoff : ∀ t ∈ Icc x y, h t ∉ K) :
    ∃ c d, a ≤ c ∧ c < x ∧ y < d ∧ d ≤ b ∧ h c ∈ K ∧ h d ∈ K ∧
      Disjoint (h '' Ioo c d) K := by
  have hl : IsCompact (Icc a x ∩ h ⁻¹' K) := isCompact_Icc.of_isClosed_subset
    ((hc.mono (Icc_subset_Icc_right (hxy.trans hyb.le))).preimage_isClosed_of_isClosed
      isClosed_Icc hk) inter_subset_left
  have hr : IsCompact (Icc y b ∩ h ⁻¹' K) := isCompact_Icc.of_isClosed_subset
    ((hc.mono (Icc_subset_Icc_left (hax.le.trans hxy))).preimage_isClosed_of_isClosed
      isClosed_Icc hk) inter_subset_left
  obtain ⟨c, ⟨⟨hac, hcx⟩, hck⟩, hlast⟩ := hl.exists_isGreatest ⟨a, ⟨le_rfl, hax.le⟩, ha⟩
  obtain ⟨d, ⟨⟨hyd, hdb⟩, hdk⟩, hfirst⟩ := hr.exists_isLeast ⟨b, ⟨hyb.le, le_rfl⟩, hb⟩
  refine ⟨c, d, hac, hcx.lt_of_ne ?_, hyd.lt_of_ne ?_, hdb, hck, hdk, ?_⟩
  · rintro rfl
    exact hoff _ (left_mem_Icc.mpr hxy) hck
  · rintro rfl
    exact hoff _ (right_mem_Icc.mpr hxy) hdk
  rw [disjoint_left]
  rintro _ ⟨t, ⟨hct, htd⟩, rfl⟩ ht
  rcases le_total t x with htx | hxt
  · exact hct.not_ge (hlast ⟨⟨hac.trans hct.le, htx⟩, ht⟩)
  rcases le_total t y with hty | hyt
  · exact hoff t ⟨hxt, hty⟩ ht
  exact htd.not_ge (hfirst ⟨⟨hyt, htd.le.trans hdb⟩, ht⟩)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stereographic coordinates identify the sphere minus any chosen pole
with the complex plane. -/
theorem sphere_puncture (hd : Module.finrank ℝ E = 3) (w : sphere (0 : E) 1) :
    Nonempty (({w}ᶜ : Set (sphere (0 : E) 1)) ≃ₜ ℂ) := by
  let _ : Fact (Module.finrank ℝ E = 2 + 1) := ⟨hd⟩
  let e := stereographic' 2 w
  let L := Complex.orthonormalBasisOneI.repr.symm.toHomeomorph
  exact ⟨((Homeomorph.setCongr (stereographic'_source w).symm).trans
    e.toHomeomorphSourceTarget).trans ((Homeomorph.setCongr (stereographic'_target w)).trans
      ((Homeomorph.Set.univ _).trans L))⟩

theorem sphere_locally_path_connected (hd : Module.finrank ℝ E = 3) :
    LocallyPathConnectedSpace (sphere (0 : E) 1) := by
  let _ : Fact (Module.finrank ℝ E = 2 + 1) := ⟨hd⟩
  exact ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) _

end Quadrisecants.Face
