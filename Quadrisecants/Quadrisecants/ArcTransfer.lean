import Quadrisecants.WildTransfer

/-! The compact arc statement uses a symmetric interval about an
interior wild time. There is no manifold assumption at its endpoints. -/

namespace Quadrisecants.Face
open Set Metric Wild Local Angular Family Trace

theorem DiskTheorem.arc_transfer {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : DiskTheorem (sphere (0:E) 1)) (hd : Module.finrank ℝ E = 3)
    {γ : ℝ → E} {B : ℝ} (hb : 0 < B)
    (hc : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hm : marked (γ '' Icc (-B) B) = ∅) (hw : ¬FlatAt (γ '' Icc (-B) B) (γ 0))
    (ι M N : Type*) [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N] :
    let K := Crossing.arc γ B
    ∃ w : Window K, Nonempty (Coordinates w) ∧
      ∀ V : Set E, IsOpen V → 0 ∈ V →
        ∃ (P : Patch w K V) (r : ℝ), P.Moving r ∧ ball 0 r ⊆ V ∧
          ∀ O ⊆ ball (0 : E) r, ∀ {W : ι → Set ↥O}
            {g : ι → ι → ↥O → (M →ₗ[ℚ] M)} {q : M →ₗ[ℚ] N} {d : ι → ι → ↥O → N}
            (A : Atlas (restricted P.mapPoint P.solid O) W g q d), Descends A := by
  intro K
  have h0 : (0 : ℝ) ∈ Icc (-B) B := ⟨neg_nonpos.mpr hb.le,hb.le⟩
  obtain ⟨c⟩ := h.crossing hd hb hc hi (fiber_encard_le_two hi h0 hm) hw
  obtain ⟨w,⟨coord⟩⟩ := c.window_coords hb hc hi hm
  have hK : IsClosed K := closed_sub (isCompact_Icc.image_of_continuousOn hc).isClosed (γ 0)
  have mem : (0 : E) ∈ K := ⟨γ 0,⟨0,h0,rfl⟩,sub_self _⟩
  have em : marked K = ∅ := marked_sub hm (γ 0)
  refine ⟨w,⟨coord⟩,?_⟩
  intro V op hv
  obtain ⟨P⟩ := w.patch hK mem em op hv inter_subset_right
  obtain ⟨r,hr⟩ := P.moving
  refine ⟨P,r,hr,hr.contained,?_⟩
  intro O s W g q d A
  exact hr.transfer em coord s A

end Quadrisecants.Face
