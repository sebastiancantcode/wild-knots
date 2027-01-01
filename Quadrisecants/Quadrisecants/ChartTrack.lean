import Quadrisecants.Cone

/-!
# Coordinates of an embedded arc in a closed cone

Keep the times at which the arc belongs to the chart cone. This is a
compact set, including any visits to the origin. Angular coordinates
at zero radius may be chosen arbitrarily. At positive radius the chart
embedding recovers them continuously from the normalized arc.
-/

namespace Quadrisecants.ChartTrack

open Set Realize Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {γ : ℝ → E} {c R : ℝ} {φ : Coord → Coord → E}

def times (γ : ℝ → E) (c : ℝ) (φ : Coord → Coord → E) (R : ℝ) : Set ℝ :=
  {t ∈ Icc (-c) c | γ t ∈ region φ R}

abbrev T (γ : ℝ → E) (c : ℝ) (φ : Coord → Coord → E) (R : ℝ) :=
  ↥(times γ c φ R)

theorem compact_times (hφ : Chart φ) (hc : ContinuousOn γ (Icc (-c) c)) (R : ℝ) :
    IsCompact (times γ c φ R) := by
  have hclosed := hc.preimage_isClosed_of_isClosed isClosed_Icc (compact_region hφ R).isClosed
  exact (isCompact_Icc (a := -c) (b := c)).of_isClosed_subset hclosed (fun _ ht => ht.1)

theorem compact_space (hφ : Chart φ) (hc : ContinuousOn γ (Icc (-c) c)) (R : ℝ) :
    CompactSpace (T γ c φ R) :=
  isCompact_iff_compactSpace.mp (compact_times hφ hc R)

/-- Every point bounded by the cone radius with direction in the
chart is represented. Zero belongs regardless of its direction. -/
theorem outside {t : ℝ} (ht : t ∈ Icc (-c) c) (hbound : ‖γ t‖ ≤ R)
    (hn : t ∉ times γ c φ R) :
    γ t ≠ 0 ∧ ‖γ t‖⁻¹ • γ t ∉ range (Function.uncurry φ) := by
  let r : Height.Segment 0 R := ⟨‖γ t‖, norm_nonneg _, hbound⟩
  have he : γ t ≠ 0 := by
    intro he
    let z : Coord := ⟨0, by simp⟩
    apply hn
    refine ⟨ht, (z,r), z, ?_⟩
    change ‖γ t‖ • φ z z = γ t
    simp [he]
  refine ⟨he, ?_⟩
  rintro ⟨⟨x,y⟩, hxy⟩
  apply hn
  refine ⟨ht, (x,r), y, ?_⟩
  change ‖γ t‖ • φ x y = γ t
  rw [show φ x y = ‖γ t‖⁻¹ • γ t from hxy, smul_inv_smul₀ (norm_ne_zero_iff.mpr he)]

/-- Geometric inputs for an angular opening. A choice of parameter
neighborhoods and the two sides of the contact set is separate. -/
structure Data (γ : ℝ → E) (c : ℝ) (φ : Coord → Coord → E) (R : ℝ) where
  x : T γ c φ R → Coord
  r : T γ c φ R → Height.Segment 0 R
  y : T γ c φ R → Coord
  continuous_r : Continuous r
  continuous_x : ContinuousOn x {t | 0 < (r t : ℝ)}
  continuous_y : ContinuousOn y {t | 0 < (r t : ℝ)}
  below : ∀ t ∈ {t | 0 < (r t : ℝ)}, (r t : ℝ) < R
  embedded : InjOn (fun t => ((x t,r t),y t)) {t | 0 < (r t : ℝ)}
  norm_eq : ∀ t, ‖γ t.val‖ = (r t : ℝ)
  point_eq : ∀ t, γ t.val = point φ (x t,r t) (y t)

private theorem continuous_arc (hc : ContinuousOn γ (Icc (-c) c)) :
    Continuous (fun t : T γ c φ R => γ t.val) :=
  (hc.mono (show times γ c φ R ⊆ Icc (-c) c from fun _ ht => ht.1)).domRestrict

/-- All choices of coordinates realizing the arc satisfy the continuity
and injectivity requirements. At the origin the representation imposes
no condition on the angular coordinates. -/
def of_coordinates (hφ : Chart φ) (hc : ContinuousOn γ (Icc (-c) c))
    (hi : InjOn γ (Icc (-c) c)) (hbound : ∀ t ∈ Icc (-c) c, ‖γ t‖ < R)
    (x : T γ c φ R → Coord) (r : T γ c φ R → Height.Segment 0 R) (y : T γ c φ R → Coord)
    (hp : ∀ t, γ t.val = point φ (x t,r t) (y t)) : Data γ c φ R := by
  have hn (t : T γ c φ R) : ‖γ t.val‖ = (r t : ℝ) := by
    rw [hp t, norm_point hφ]
  have ca : Continuous (fun t : T γ c φ R => γ t.val) := continuous_arc hc
  have cr : Continuous r := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    exact ca.norm.congr (fun t => hn t)
  let U := {t | 0 < (r t : ℝ)}
  have hdir : ContinuousOn (fun t : T γ c φ R => ‖γ t.val‖⁻¹ • γ t.val) U := by
    apply ContinuousOn.smul _ ca.continuousOn
    exact ca.norm.continuousOn.inv₀ fun t ht => (hn t).trans_ne (ne_of_gt ht)
  have hxy : ContinuousOn (fun t => (x t,y t)) U := by
    have he := (hφ.continuous.isClosedEmbedding hφ.injective).toIsEmbedding
    apply he.continuousOn_iff.mpr
    apply hdir.congr
    intro t ht
    change φ (x t) (y t) = ‖γ t.val‖⁻¹ • γ t.val
    rw [hp t]
    exact (direction_point hφ (b := (x t,r t)) ht (y t)).symm
  refine ⟨x, r, y, cr, hxy.fst, hxy.snd, ?_, ?_, hn, hp⟩
  · intro t _
    exact (hn t).symm.trans_lt (hbound _ t.property.1)
  · intro t _ u _ he
    apply Subtype.ext
    apply hi t.property.1 u.property.1
    rw [hp t, hp u]
    exact congrArg (Function.uncurry (point φ (R := R))) he

theorem exists_data (hφ : Chart φ) (hc : ContinuousOn γ (Icc (-c) c))
    (hi : InjOn γ (Icc (-c) c)) (hbound : ∀ t ∈ Icc (-c) c, ‖γ t‖ < R) :
    Nonempty (Data γ c φ R) := by
  have hex (t : T γ c φ R) : ∃ (b : Base R) (y : Coord), point φ b y = γ t.val :=
    t.property.2
  choose b y he using hex
  exact ⟨of_coordinates hφ hc hi hbound (fun t => (b t).1) (fun t => (b t).2) y
    (fun t => (he t).symm)⟩

namespace Data

variable (d : Data γ c φ R)

theorem direction_eq (hφ : Chart φ) {t : T γ c φ R} (ht : 0 < (d.r t : ℝ)) :
    ‖γ t.val‖⁻¹ • γ t.val = φ (d.x t) (d.y t) := by
  rw [d.point_eq t]
  exact direction_point hφ (b := (d.x t,d.r t)) ht _

theorem zero_iff (hi : InjOn γ (Icc (-c) c)) (h0 : γ 0 = 0) (t : T γ c φ R) :
    (d.r t : ℝ) = 0 ↔ t.val = 0 := by
  rw [← d.norm_eq, norm_eq_zero]
  have hc : 0 ≤ c := neg_le_self_iff.mp (t.property.1.1.trans t.property.1.2)
  exact ⟨fun h => hi t.property.1 ⟨neg_nonpos.mpr hc,hc⟩ (h.trans h0.symm),
    fun h => (congrArg γ h).trans h0⟩

/-- The parameter of a represented point is unique even at radius zero. -/
theorem time_eq (hi : InjOn γ (Icc (-c) c)) {s : ℝ} (hs : s ∈ Icc (-c) c)
    {t : T γ c φ R} (he : γ s = point φ (d.x t,d.r t) (d.y t)) : s = t.val :=
  hi hs t.property.1 (he.trans (d.point_eq t).symm)

/-- The positive-radius coordinate track is a topological embedding.
Composing with the cone map recovers the original embedded arc. -/
theorem positive_embedding (hφ : Chart φ) (hc : ContinuousOn γ (Icc (-c) c))
    (hi : InjOn γ (Icc (-c) c)) :
    Topology.IsEmbedding (fun t : {t | 0 < (d.r t : ℝ)} =>
      ((d.x t.val, d.r t.val), d.y t.val)) := by
  let _ := compact_space hφ hc R
  have ci : Function.Injective (fun t : T γ c φ R => γ t.val) :=
    fun t u he => Subtype.ext (hi t.property.1 u.property.1 he)
  have emb := ((continuous_arc hc).isClosedEmbedding ci).toIsEmbedding
  have ct := ((d.continuous_x.prodMk d.continuous_r.continuousOn).prodMk
    d.continuous_y).domRestrict
  apply Topology.IsEmbedding.of_comp ct (continuous_point hφ)
  have hcomp := emb.comp (Topology.IsEmbedding.subtypeVal
    (p := fun t => 0 < (d.r t : ℝ)))
  convert hcomp using 1
  funext t
  exact (d.point_eq t.val).symm

/-- A noncentral arc point is either represented by its own time at
positive radius or has direction outside the entire chart. -/
theorem covered (hi : InjOn γ (Icc (-c) c)) (h0 : γ 0 = 0)
    (hbound : ∀ t ∈ Icc (-c) c, ‖γ t‖ < R) (t : ℝ) (ht : t ∈ Icc (-c) c \ {0}) :
    (∃ i, 0 < (d.r i : ℝ) ∧ γ t = point φ (d.x i,d.r i) (d.y i)) ∨
      (γ t ≠ 0 ∧ ‖γ t‖⁻¹ • γ t ∉ range (Function.uncurry φ)) := by
  by_cases hin : t ∈ times γ c φ R
  · let i : T γ c φ R := ⟨t,hin⟩
    have hr : (d.r i : ℝ) ≠ 0 := fun he => ht.2 ((d.zero_iff hi h0 i).mp he)
    exact .inl ⟨i, (d.r i).property.1.lt_of_ne hr.symm, d.point_eq i⟩
  exact .inr (outside ht.1 (hbound t ht.1).le hin)

end Data
end Quadrisecants.ChartTrack
