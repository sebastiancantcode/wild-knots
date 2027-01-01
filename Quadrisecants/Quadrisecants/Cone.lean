import Quadrisecants.Realize
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# A closed cone over a spherical chart

The angular square is embedded in the unit sphere, with a relative
neighborhood of each image point from the interior of the square.
The radius and both chart coordinates are recoverable off the center.
The only possible frontier points are on the four angular faces, the
outer sphere, or the center.
-/

noncomputable section
namespace Quadrisecants.Cone

open Set Metric Filter Quadrisecants.Realize
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- The neighborhood condition is relative to the unit sphere. -/
structure Chart (φ : Coord → Coord → E) : Prop where
  unit : ∀ x y, ‖φ x y‖ = 1
  continuous : Continuous (Function.uncurry φ)
  injective : Function.Injective (Function.uncurry φ)
  inside : ∀ x y : Coord, |(x : ℝ)| < 1 → |(y : ℝ)| < 1 →
    range (Function.uncurry φ) ∈ 𝓝[sphere (0 : E) 1] (φ x y)

variable [NormedSpace ℝ E]

def point (φ : Coord → Coord → E) {R : ℝ} (b : Base R) (y : Coord) : E :=
  (b.2 : ℝ) • φ b.1 y

def region (φ : Coord → Coord → E) (R : ℝ) : Set E :=
  {v | ∃ (b : Base R) (y : Coord), point φ b y = v}

variable {φ : Coord → Coord → E} {R : ℝ} {b b' : Base R} {y y' : Coord}

theorem point_mem (φ : Coord → Coord → E) (b : Base R) (y : Coord) :
    point φ b y ∈ region φ R := ⟨b, y, rfl⟩

theorem point_zero (φ : Coord → Coord → E) (hr : (b.2 : ℝ) = 0) (y : Coord) :
    point φ b y = 0 := by rw [point, hr, zero_smul]

theorem norm_point (hφ : Chart φ) (b : Base R) (y : Coord) :
    ‖point φ b y‖ = (b.2 : ℝ) := by
  rw [point, norm_smul_of_nonneg b.2.property.1, hφ.unit, mul_one]

theorem continuous_point (hφ : Chart φ) :
    Continuous (Function.uncurry (point φ (R := R))) :=
  continuous_fst.snd.subtype_val.smul
    (hφ.continuous.comp (continuous_fst.fst.prodMk continuous_snd))

theorem region_eq_range (φ : Coord → Coord → E) (R : ℝ) :
    region φ R = range (Function.uncurry (point φ (R := R))) := by
  ext v
  exact ⟨fun ⟨x, y, he⟩ => ⟨(x, y), he⟩, fun ⟨⟨x, y⟩, he⟩ => ⟨x, y, he⟩⟩

theorem compact_region (hφ : Chart φ) (R : ℝ) : IsCompact (region φ R) := by
  rw [region_eq_range]
  exact isCompact_range (continuous_point hφ)

theorem direction_point (hφ : Chart φ) (hr : 0 < (b.2 : ℝ)) (y : Coord) :
    ‖point φ b y‖⁻¹ • point φ b y = φ b.1 y := by
  rw [norm_point hφ, point, inv_smul_smul₀ hr.ne']

/-- At positive radius equality of points forces equality of all coordinates. -/
theorem unique (hφ : Chart φ) (hr : 0 < (b.2 : ℝ)) (he : point φ b y = point φ b' y') :
    b = b' ∧ y = y' := by
  have hr' : (b.2 : ℝ) = (b'.2 : ℝ) := by
    rw [← norm_point hφ b y, he, norm_point hφ]
  have hc : φ b.1 y = φ b'.1 y' := by
    unfold point at he
    rw [← hr'] at he
    exact (smul_right_inj hr.ne').mp he
  have hxy : (b.1, y) = (b'.1, y') := hφ.injective hc
  have hx : b.1 = b'.1 := congrArg (Prod.fst : Coord × Coord → Coord) hxy
  exact ⟨Prod.ext hx (Subtype.ext hr'), congrArg Prod.snd hxy⟩

/-- A neighborhood of an interior point is obtained by keeping its norm
strictly between the radial bounds and its direction in the angular patch. -/
theorem interior_point (hφ : Chart φ) (hx : |(b.1 : ℝ)| < 1) (hy : |(y : ℝ)| < 1)
    (hr : 0 < (b.2 : ℝ)) (hR : (b.2 : ℝ) < R) :
    point φ b y ∈ interior (region φ R) := by
  let p := point φ b y
  let d : E → E := fun v => ‖v‖⁻¹ • v
  have hn : ‖p‖ ∈ Ioo 0 R := by
    rw [show ‖p‖ = (b.2 : ℝ) from norm_point hφ b y]
    exact ⟨hr, hR⟩
  have hd : ContinuousAt d p :=
    (continuous_norm.continuousAt.inv₀ hn.1.ne').smul continuousAt_id
  obtain ⟨U, hU, hpatch⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hφ.inside _ _ hx hy)
  have hu : U ∈ 𝓝 (d p) := by
    rw [show d p = φ b.1 y from direction_point hφ hr y]
    exact hU
  have hnear : (fun v : E => ‖v‖) ⁻¹' Ioo 0 R ∈ 𝓝 p :=
    continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hn)
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset (inter_mem hnear (hd.preimage_mem_nhds hu)) ?_
  rintro v ⟨hv, hvU⟩
  have hv' : ‖v‖ ∈ Ioo 0 R := hv
  have hdir : d v ∈ sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm]
    dsimp [d]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv'.1.ne']
  obtain ⟨⟨s, t⟩, he⟩ := hpatch ⟨hvU, hdir⟩
  refine ⟨(s, ⟨‖v‖, hv'.1.le, hv'.2.le⟩), t, ?_⟩
  change ‖v‖ • φ s t = v
  rw [show φ s t = ‖v‖⁻¹ • v from he, smul_inv_smul₀ hv'.1.ne']

theorem boundary (hφ : Chart φ) (hp : point φ b y ∈ frontier (region φ R)) :
    |(b.1 : ℝ)| = 1 ∨ |(y : ℝ)| = 1 ∨ (b.2 : ℝ) = 0 ∨ (b.2 : ℝ) = R := by
  rcases (abs_le.mpr b.1.property).eq_or_lt with hx | hx
  · exact .inl hx
  rcases (abs_le.mpr y.property).eq_or_lt with hy | hy
  · exact .inr (.inl hy)
  rcases b.2.property.1.eq_or_lt with hr | hr
  · exact .inr (.inr (.inl hr.symm))
  rcases b.2.property.2.eq_or_lt with hR | hR
  · exact .inr (.inr (.inr hR))
  exact (hp.2 (interior_point hφ hx hy hr hR)).elim

end Quadrisecants.Cone
