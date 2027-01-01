import Quadrisecants.Secant
import Mathlib.Topology.TietzeExtension

/-!
# Straightening a compact graph in the parameter plane

The change of coordinates preserves the first parameter. After straightening,
one vertical half-height works on a neighborhood of the entire projection.
-/

noncomputable section
namespace Quadrisecants.Shear

open Set

variable {Z U : Set (ℝ × ℝ)} {K : Set ℝ}

/-- Subtract a continuous height and leave the horizontal coordinate fixed. -/
def shear (g : ℝ → ℝ) (hg : Continuous g) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1, p.2 - g p.1)
  invFun p := (p.1, p.2 + g p.1)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))

@[simp] theorem shear_apply (g : ℝ → ℝ) (hg : Continuous g) (p : ℝ × ℝ) :
    shear g hg p = (p.1, p.2 - g p.1) := rfl

@[simp] theorem shear_symm_apply (g : ℝ → ℝ) (hg : Continuous g) (p : ℝ × ℝ) :
    (shear g hg).symm p = (p.1, p.2 + g p.1) := rfl

theorem mem_image_shear_iff {g : ℝ → ℝ} (hg : Continuous g) {p : ℝ × ℝ} :
    p ∈ shear g hg '' Z ↔ (p.1, p.2 + g p.1) ∈ Z := by
  rw [Homeomorph.image_eq_preimage_symm]
  rfl

/-- Extend the height over the first projection by Tietze, including for empty `Z`. -/
theorem exists_height (hk : IsCompact Z) (hi : InjOn Prod.fst Z) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ z ∈ Z, g z.1 = z.2 := by
  obtain ⟨D, hD, f, hf, hgraph⟩ := Secant.compact_graph hk
    (fun _ _ _ hz hw => congrArg Prod.snd (hi hz hw rfl))
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hD ⟨f, hf⟩
  refine ⟨g, g.continuous, ?_⟩
  rw [hgraph]
  rintro _ ⟨x, rfl⟩
  exact DFunLike.congr_fun hg x

theorem mem_axis_iff {g : ℝ → ℝ} (hg : Continuous g)
    (hz : ∀ z ∈ Z, g z.1 = z.2) {p : ℝ × ℝ} :
    p ∈ shear g hg '' Z ↔ p.1 ∈ Prod.fst '' Z ∧ p.2 = 0 := by
  constructor
  · rintro ⟨z, h, rfl⟩
    exact ⟨⟨z, h, rfl⟩, sub_eq_zero.mpr (hz z h).symm⟩
  · rintro ⟨⟨z, h, e⟩, h0⟩
    exact ⟨z, h, Prod.ext e ((sub_eq_zero.mpr (hz z h).symm).trans h0.symm)⟩

/-- The horizontal set is exactly the first projection of the original graph. -/
theorem straighten (hk : IsCompact Z) (hi : InjOn Prod.fst Z) :
    ∃ (g : ℝ → ℝ) (hg : Continuous g), (∀ z ∈ Z, g z.1 = z.2) ∧
      shear g hg '' Z = (Prod.fst '' Z) ×ˢ ({0} : Set ℝ) := by
  obtain ⟨g, hg, hz⟩ := exists_height hk hi
  exact ⟨g, hg, hz, Set.ext (fun _ => mem_axis_iff hg hz)⟩

/-- Pull a uniform closed vertical strip back inside any prescribed open
neighborhood of a compact set straightened by `H`. -/
theorem transfer_neighborhood {H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hk : IsCompact K)
    (he : H '' Z = K ×ˢ ({0} : Set ℝ)) (hu : IsOpen U) (hz : Z ⊆ U) :
    ∃ V : Set ℝ, IsOpen V ∧ K ⊆ V ∧ ∃ δ > 0, H ⁻¹' (V ×ˢ Icc (-δ) δ) ⊆ U := by
  have sub : K ×ˢ ({0} : Set ℝ) ⊆ H '' U := he ▸ image_mono hz
  obtain ⟨V, W, hv, hw, hV, hW, hvw⟩ :=
    generalized_tube_lemma hk isCompact_singleton (H.isOpen_image.mpr hu) sub
  obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hw.mem_nhds (singleton_subset_iff.mp hW))
  have hI : Icc (-δ) δ ⊆ W := by
    intro y hy
    apply hb
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
    exact hy
  refine ⟨V, hv, hV, δ, hδ, ?_⟩
  have hs : V ×ˢ Icc (-δ) δ ⊆ H '' U := (Set.prod_mono (Subset.refl V) hI).trans hvw
  simpa only [H.preimage_image] using Set.preimage_mono (f := H) hs

end Quadrisecants.Shear
