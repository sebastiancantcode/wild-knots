import Quadrisecants.Clamp

/-!
# Realization of an angular prescription in the closed chart

Write `b = (x,r)`, and replace each prescribed pair of angular heights
`(y,z)` by the physical heights `(r*y,r*z)`. The compact angular data may
contain arbitrary limiting pairs over radius zero. The scaled graph there
consists of a single pair of zero heights in each fiber.

Include the identity on the side faces, the outer radius and the whole
region `r ≤ |w|`. This supplies both sets of required endpoints, ±r and ±R.
-/

noncomputable section
namespace Quadrisecants.Realize

open Set Height

abbrev Coord := Segment (-1) 1
abbrev Base (R : ℝ) := Coord × Segment 0 R
abbrev Level (R : ℝ) := Segment (-R) R
abbrev Box (R : ℝ) := Base R × Level R
abbrev Datum (R : ℝ) := Base R × Coord × Coord

variable {R ε : ℝ} {D : Set (Datum R)}

/-- Conditions on a compact angular prescription. All compatibility
conditions concern positive radii only. -/
structure Admissible (D : Set (Datum R)) (ε : ℝ) : Prop where
  compact : IsCompact D
  unique : ∀ {b y z z'}, (b,y,z) ∈ D → (b,y,z') ∈ D → 0 < (b.2 : ℝ) → z = z'
  strict : ∀ {b y z y' z'}, (b,y,z) ∈ D → (b,y',z') ∈ D → 0 < (b.2 : ℝ) →
    y < y' → z < z'
  boundary : ∀ {b y z}, (b,y,z) ∈ D → 0 < (b.2 : ℝ) →
    |(b.1 : ℝ)| = 1 ∨ (b.2 : ℝ) = R ∨ |(y : ℝ)| = 1 → z = y
  interior : ∀ {b y z}, (b,y,z) ∈ D → 0 < (b.2 : ℝ) → |(y : ℝ)| < 1 → |(z : ℝ)| < 1
  bound : ∀ {b y z}, (b,y,z) ∈ D → 0 < (b.2 : ℝ) → |(z : ℝ) - y| ≤ ε

/-- Scaling embeds the angular interval in the physical interval at positive
radius, and collapses it at zero. -/
def scale (b : Base R) (y : Coord) : Level R :=
  ⟨(b.2 : ℝ) * (y : ℝ), abs_le.mp (by
    rw [abs_mul, abs_of_nonneg b.2.property.1]
    exact (mul_le_of_le_one_right b.2.property.1 (abs_le.mpr y.property)).trans b.2.property.2)⟩

@[simp] theorem coe_scale (b : Base R) (y : Coord) :
    (scale b y : ℝ) = (b.2 : ℝ) * y := rfl

theorem scale_zero {b : Base R} (h : (b.2 : ℝ) = 0) (y : Coord) :
    (scale b y : ℝ) = 0 := by rw [coe_scale, h, zero_mul]

theorem scale_inside {b : Base R} {y : Coord} (hr : 0 < (b.2 : ℝ)) (hy : |(y : ℝ)| < 1) :
    |(scale b y : ℝ)| < (b.2 : ℝ) := by
  rw [coe_scale, abs_mul, abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr hy

/-- The region prescribed to stay fixed. -/
def Fixed (b : Base R) (w : Level R) : Prop :=
  |(b.1 : ℝ)| = 1 ∨ (b.2 : ℝ) = R ∨ (b.2 : ℝ) ≤ |(w : ℝ)|

private def Entry (D : Set (Datum R)) (b : Base R) (t u : Level R) : Prop :=
  (∃ y z, (b,y,z) ∈ D ∧ t = scale b y ∧ u = scale b z) ∨ (Fixed b t ∧ u = t)

private theorem closed_entry (hc : IsCompact D) :
    IsClosed {p : Box R × Level R | Entry D p.1.1 p.1.2 p.2} := by
  let F : Datum R → Box R × Level R := fun d =>
    ((d.1, scale d.1 d.2.1), scale d.1 d.2.2)
  have hF : Continuous F := by
    unfold F scale
    fun_prop
  have hf : IsClosed {p : Box R × Level R | Fixed p.1.1 p.1.2 ∧ p.2 = p.1.2} := by
    have hx : Continuous (fun p : Box R × Level R => (p.1.1.1 : ℝ)) :=
      continuous_fst.fst.fst.subtype_val
    have hr : Continuous (fun p : Box R × Level R => (p.1.1.2 : ℝ)) :=
      continuous_fst.fst.snd.subtype_val
    have ht : Continuous (fun p : Box R × Level R => (p.1.2 : ℝ)) :=
      continuous_fst.snd.subtype_val
    exact ((isClosed_eq hx.abs continuous_const).union
      ((isClosed_eq hr continuous_const).union (isClosed_le hr ht.abs))).inter
        (isClosed_eq continuous_snd continuous_fst.snd)
  have hd : {p : Box R × Level R | ∃ y z, (p.1.1,y,z) ∈ D ∧
      p.1.2 = scale p.1.1 y ∧ p.2 = scale p.1.1 z} = F '' D := by
    ext ⟨⟨b,t⟩,u⟩
    constructor
    · rintro ⟨y,z,hy,ht,hu⟩
      exact ⟨(b,y,z), hy, Prod.ext (Prod.ext rfl ht.symm) hu.symm⟩
    · rintro ⟨⟨b',y,z⟩,h,he⟩
      rw [← he]
      exact ⟨y,z,h,rfl,rfl⟩
  have hs := (hc.image hF).isClosed
  rw [← hd] at hs
  exact hs.union hf

private theorem closed_domain (hc : IsCompact D) :
    IsClosed {p : Box R | ∃ u, Entry D p.1 p.2 u} := by
  have he : {p : Box R | ∃ u, Entry D p.1 p.2 u} =
      Prod.fst '' {p : Box R × Level R | Entry D p.1.1 p.1.2 p.2} := by
    ext p
    simp
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (closed_entry hc)

variable {b : Base R} {t u v w : Level R}

private theorem moves_inside (hD : Admissible D ε) (he : Entry D b t u) (hne : u ≠ t) :
    |(b.1 : ℝ)| ≠ 1 ∧ (b.2 : ℝ) ≠ R ∧
      |(t : ℝ)| < (b.2 : ℝ) ∧ |(u : ℝ)| < (b.2 : ℝ) := by
  rcases he with ⟨y,z,h,rfl,rfl⟩ | ⟨_,h⟩
  · have hr : 0 < (b.2 : ℝ) := by
      rcases b.2.property.1.eq_or_lt with h0 | hp
      · exact (hne (Subtype.ext ((scale_zero h0.symm z).trans (scale_zero h0.symm y).symm))).elim
      exact hp
    have hn : z ≠ y := fun h => hne (congrArg (scale b) h)
    have hy : |(y : ℝ)| < 1 := lt_of_le_of_ne (abs_le.mpr y.property)
      (fun he => hn (hD.boundary h hr (.inr (.inr he))))
    exact ⟨fun hx => hn (hD.boundary h hr (.inl hx)),
      fun hr' => hn (hD.boundary h hr (.inr (.inl hr'))),
      scale_inside hr hy, scale_inside hr (hD.interior h hr hy)⟩
  exact (hne h).elim

/-- A moving pair stays strictly on one side of any fixed height. -/
private theorem compare_fixed (hD : Admissible D ε) (he : Entry D b t u) (hw : Fixed b w) :
    (t < w ↔ u < w) ∧ (w < t ↔ w < u) := by
  by_cases hu : u = t
  · simp [hu]
  obtain ⟨hx,hr,ht,hu'⟩ := moves_inside hD he hu
  have hw' := (hw.resolve_left hx).resolve_left hr
  change ((t : ℝ) < w ↔ (u : ℝ) < w) ∧ ((w : ℝ) < t ↔ (w : ℝ) < u)
  rcases le_total 0 (w : ℝ) with hp | hn
  · rw [abs_of_nonneg hp] at hw'
    have h₁ := (abs_lt.mp ht).2.trans_le hw'
    have h₂ := (abs_lt.mp hu').2.trans_le hw'
    exact ⟨iff_of_true h₁ h₂, iff_of_false (not_lt.mpr h₁.le) (not_lt.mpr h₂.le)⟩
  rw [abs_of_nonpos hn] at hw'
  have h₁ : (w : ℝ) < t := by linarith only [hw', (abs_lt.mp ht).1]
  have h₂ : (w : ℝ) < u := by linarith only [hw', (abs_lt.mp hu').1]
  exact ⟨iff_of_false (not_lt.mpr h₁.le) (not_lt.mpr h₂.le), iff_of_true h₁ h₂⟩

private theorem entry_lt_iff (hD : Admissible D ε)
    (he : Entry D b t u) (he' : Entry D b v w) : t < v ↔ u < w := by
  rcases he with hs | ⟨hf,rfl⟩
  · rcases he' with ⟨y',z',h',rfl,rfl⟩ | ⟨hf,rfl⟩
    · obtain ⟨y,z,h,rfl,rfl⟩ := hs
      change (b.2 : ℝ) * y < (b.2 : ℝ) * y' ↔ (b.2 : ℝ) * z < (b.2 : ℝ) * z'
      rcases b.2.property.1.eq_or_lt with hr | hr
      · simp [hr.symm]
      rw [mul_lt_mul_iff_right₀ hr, mul_lt_mul_iff_right₀ hr]
      refine ⟨hD.strict h h' hr, fun hz => ?_⟩
      rcases lt_trichotomy y y' with hy | hy | hy
      · exact hy
      · subst y'
        exact (hz.ne (congrArg Subtype.val (hD.unique h h' hr))).elim
      exact (not_lt_of_ge (hD.strict h' h hr hy).le hz).elim
    exact (compare_fixed hD (.inl hs) hf).1
  exact (compare_fixed hD he' hf).2

private theorem entry_unique (hD : Admissible D ε)
    (he : Entry D b t u) (he' : Entry D b t v) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · exact ((entry_lt_iff hD he he').mpr h).false.elim
  · exact h
  exact ((entry_lt_iff hD he' he).mpr h).false.elim

private theorem entry_bound (hε : 0 ≤ ε) (hD : Admissible D ε) (he : Entry D b t u) :
    |(u : ℝ) - t| ≤ ε * (b.2 : ℝ) := by
  rcases he with ⟨y,z,h,rfl,rfl⟩ | ⟨_,rfl⟩
  · rcases b.2.property.1.eq_or_lt with h0 | hr
    · simp [h0.symm]
    rw [coe_scale, coe_scale, ← mul_sub, abs_mul, abs_of_pos hr, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hD.bound h hr) hr.le
  rw [sub_self, abs_zero]
  exact mul_nonneg hε b.2.property.1

/-- The ambient extension preserves the base, is strictly increasing on
fibers and realizes the scaled data. Both directions satisfy the same
pointwise displacement estimate, including at radius zero. -/
structure Realizes (D : Set (Datum R)) (ε : ℝ) (H : Box R ≃ₜ Box R) : Prop where
  base : ∀ p, (H p).1 = p.1
  increasing : ∀ b : Base R, StrictMono (fun t => (H (b,t)).2)
  prescribed : ∀ {b y z}, (b,y,z) ∈ D → H (b,scale b y) = (b,scale b z)
  fixed : ∀ {b t}, Fixed b t → H (b,t) = (b,t)
  bound : ∀ p, |((H p).2 : ℝ) - p.2| ≤ ε * (p.1.2 : ℝ)
  inverse_bound : ∀ p, |((H.symm p).2 : ℝ) - p.2| ≤ ε * (p.1.2 : ℝ)

/-- Compact angular prescriptions satisfying the fiber conditions have
an ambient realization with tolerance proportional to the radius. -/
theorem realize (hR : 0 ≤ R) (hε : 0 ≤ ε) (hD : Admissible D ε) :
    ∃ H : Box R ≃ₜ Box R, Realizes D ε H := by
  have hab := neg_le_self hR
  let E : Set (Box R) := {p | ∃ u, Entry D p.1 p.2 u}
  have hE : IsClosed E := closed_domain hD.compact
  let g : E → Level R := fun p => p.property.choose
  have hg (p : E) : Entry D p.1.1 p.1.2 (g p) := p.property.choose_spec
  have hgc : Continuous g := by
    apply continuous_of_isClosed_graph
    have heq : Function.graph g = (fun p : E × Level R => (p.1.val,p.2)) ⁻¹'
        {p : Box R × Level R | Entry D p.1.1 p.1.2 p.2} := by
      ext ⟨p,u⟩
      change g p = u ↔ Entry D p.1.1 p.1.2 u
      exact ⟨fun h => h ▸ hg p, entry_unique hD (hg p)⟩
    rw [heq]
    exact (closed_entry hD.compact).preimage (continuous_fst.subtype_val.prodMk continuous_snd)
  have hm : FiberwiseStrictMono g := by
    intro p q hb ht
    have hq := hg q
    rw [← hb] at hq
    exact (entry_lt_iff hD (hg p) hq).mp ht
  have hlo (b : Base R) : Entry D b (lower hab) (lower hab) := by
    refine .inr ⟨.inr (.inr ?_), rfl⟩
    change (b.2 : ℝ) ≤ |-R|
    rw [abs_neg, abs_of_nonneg hR]
    exact b.2.property.2
  have hhi (b : Base R) : Entry D b (upper hab) (upper hab) :=
    .inr ⟨.inr (.inr (b.2.property.2.trans (le_abs_self R))), rfl⟩
  let δ : Base R → ℝ := fun b => ε * (b.2 : ℝ)
  have hcδ : Continuous δ := continuous_const.mul continuous_snd.subtype_val
  obtain ⟨H,hbase,hmono,hdata,hbound,hinv⟩ := Clamp.height_extension hab hE hgc hm
    (fun b => ⟨_,hlo b⟩) (fun b => ⟨_,hhi b⟩)
    (fun b => entry_unique hD (hg _) (hlo b)) (fun b => entry_unique hD (hg _) (hhi b))
    hcδ (fun b => mul_nonneg hε b.2.property.1) (fun p => entry_bound hε hD (hg p))
  have act {b : Base R} {t u : Level R} (he : Entry D b t u) : H (b,t) = (b,u) :=
    (hdata ⟨(b,t), u, he⟩).trans (Prod.ext rfl (entry_unique hD (hg _) he))
  exact ⟨H,hbase,hmono,fun h => act (.inl ⟨_,_,h,rfl,rfl⟩),
    fun hf => act (.inr ⟨hf,rfl⟩),hbound,hinv⟩

variable {H : Box R ≃ₜ Box R}

/-- In particular all the faces prescribed in the splitting construction
are fixed, including the inner pair of heights ±r. -/
theorem Realizes.fixes_faces (h : Realizes D ε H)
    (hf : |(b.1 : ℝ)| = 1 ∨ (b.2 : ℝ) = R ∨ |(t : ℝ)| = (b.2 : ℝ) ∨ |(t : ℝ)| = R) :
    H (b,t) = (b,t) := by
  apply h.fixed
  exact hf.imp_right (fun h' => h'.imp_right (fun he =>
    he.elim (fun e => e.ge) (fun e => b.2.property.2.trans_eq e.symm)))

/-- No choice of angular limit is needed at the center. -/
theorem Realizes.fixes_center (h : Realizes D ε H) (hr : (b.2 : ℝ) = 0) :
    H (b,t) = (b,t) :=
  h.fixed (.inr (.inr (hr.trans_le (abs_nonneg _))))

/-- Uniform angular control after dividing by the preserved positive radius. -/
theorem Realizes.angular_bounds (h : Realizes D ε H) (hr : 0 < (b.2 : ℝ)) (y : Coord) :
    |((H (b,scale b y)).2 : ℝ) / b.2 - y| ≤ ε ∧
    |((H.symm (b,scale b y)).2 : ℝ) / b.2 - y| ≤ ε := by
  have he : (scale b y : ℝ) / b.2 = y := by
    rw [coe_scale, mul_div_cancel_left₀ _ hr.ne']
  simpa only [he] using And.intro (Clamp.angular_bound hr (h.bound (b,scale b y)))
    (Clamp.angular_bound hr (h.inverse_bound (b,scale b y)))

end Quadrisecants.Realize
