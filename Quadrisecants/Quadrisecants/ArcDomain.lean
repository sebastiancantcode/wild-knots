import Quadrisecants.FaceInputs
import Quadrisecants.FacePathJoin
import Quadrisecants.MissingPoint

namespace Quadrisecants.Double

open Set Metric

variable {X : Type*} [MetricSpace X]

/-- An open neighborhood of a point away from the chosen pole contains
an embedded circle, obtained by rescaling the unit circle in the chart. -/
private theorem small_circle {o x : X} (e : ({o}ᶜ : Set X) ≃ₜ ℂ)
    (hx : x ≠ o) {U : Set X} (ho : IsOpen U) (hu : x ∈ U) :
    ∃ j : ℂ → X, Continuous j ∧ Function.Injective j ∧ MapsTo j (sphere 0 1) U := by
  let i : ℂ → X := Subtype.val ∘ e.symm
  have ci : Continuous i := continuous_subtype_val.comp e.symm.continuous
  have ii : Function.Injective i := Subtype.val_injective.comp e.symm.injective
  let z := e ⟨x, hx⟩
  have hz : z ∈ i ⁻¹' U := by simpa [z, i] using hu
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (ho.preimage ci) z hz
  have c : Continuous (fun w : ℂ => (r / 2 : ℝ) • w + z) := by fun_prop
  refine ⟨fun w => i ((r / 2 : ℝ) • w + z), ci.comp c, ?_, ?_⟩
  · intro u v he
    exact smul_right_injective ℂ (half_pos hr).ne' (add_right_cancel (ii he))
  · intro w hw
    apply hsub
    rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul_of_nonneg (half_pos hr).le,
      mem_sphere_zero_iff_norm.mp hw, mul_one]
    exact half_lt_self hr

/-- A simple arc has just one complementary domain, dense in the space. -/
theorem arc_domain [CompactSpace X] (charts : ∀ w : X, Nonempty (({w}ᶜ : Set X) ≃ₜ ℂ))
    {a : unitInterval → X} (ca : Continuous a) (ia : Function.Injective a)
    {o : X} (ho : o ∉ range a) :
    Face.PathDomain (range a) (range a)ᶜ ∧ closure (range a)ᶜ = univ := by
  let g : ℝ → X := a ∘ projIcc 0 1 zero_le_one
  have cg : ContinuousOn g (Icc 0 1) := (ca.comp continuous_projIcc).continuousOn
  have ig : InjOn g (Icc 0 1) :=
    fun _ hs _ ht he => (strictMonoOn_projIcc zero_le_one).injOn hs ht (ia he)
  have eg : g '' Icc 0 1 = range a := by
    apply Subset.antisymm
    · rintro _ ⟨s, _, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨s, rfl⟩
      exact ⟨s, s.2, congrArg a (projIcc_val zero_le_one s)⟩
  have hk := isCompact_range ca
  constructor
  · have hp : IsPathConnected (range a)ᶜ := ⟨o, ho, fun _ hx =>
      Face.joined_compl charts hk isCompact_Icc g cg ig eg ho hx⟩
    let p : Path (a 0) (a 1) := ⟨⟨a, ca⟩, rfl, rfl⟩
    exact ⟨⟨_, _, p, rfl⟩, ⟨a 0, mem_range_self _, a 1, mem_range_self _, ia.ne zero_ne_one⟩,
      o, ho, (hp.isConnected.isPreconnected.connectedComponentIn ho).symm⟩
  · apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ range a
    · have hxo : x ≠ o := fun h => ho (h ▸ hx)
      obtain ⟨e⟩ := charts o
      rw [_root_.mem_closure_iff]
      intro U hU hxu
      obtain ⟨j, cj, ij, hj⟩ := small_circle e hxo hU hxu
      obtain ⟨z, hz, hn⟩ := Separator.missing_point g isCompact_Icc cg hk eg.symm.subset
        (ig.mono inter_subset_left) j cj.continuousOn ij.injOn
      exact ⟨j z, hj hz, hn⟩
    · exact subset_closure hx

end Quadrisecants.Double
