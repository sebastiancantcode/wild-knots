import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The secant construction

We work in a real normed vector space, with the marked point translated to zero.
The angular chart is used through its inverse, an injective map into the unit sphere.
The zero-set calculations below are pointwise and therefore apply to whole compact
classes of coincidences. They do not use differentiability or isolated zeros.
-/

noncomputable section
namespace Quadrisecants.Secant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
variable {T : Type*} [TopologicalSpace T]
variable {A R z : ℝ}

/-- The parameter of the line through the two old hits at heights `A` and `R`. -/
def u (A R z : ℝ) : ℝ := (A - z) / (A - R)

theorem u_mul (h : R < A) (z : ℝ) : u A R z * (A - R) = A - z :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'

theorem u_gt_one (h : R < A) (hz : z < R) : 1 < u A R z :=
  (one_lt_div (sub_pos.mpr h)).mpr (sub_lt_sub_left hz A)

theorem u_injective (h : R < A) : Function.Injective (u A R) := by
  intro z w he
  have he' := congrArg (fun t => t * (A - R)) he
  change u A R z * (A - R) = u A R w * (A - R) at he'
  rw [u_mul h, u_mul h] at he'
  exact sub_right_inj.mp he'

/-- The full affine column, before restricting its height range. -/
def column (A R : ℝ) (p q : E) (z : ℝ) : E :=
  (1 - u A R z) • p + u A R z • q

theorem column_far (A R : ℝ) (p q : E) : column A R p q A = p := by
  simp [column, u]

theorem column_near (h : R < A) (p q : E) : column A R p q R = q := by
  simp [column, u, div_self (sub_pos.mpr h).ne']

theorem column_affine (A R : ℝ) (p q : E) (z w t : ℝ) :
    column A R p q ((1 - t) * z + t * w) =
      (1 - t) • column A R p q z + t • column A R p q w := by
  have hu : u A R ((1 - t) * z + t * w) = (1 - t) * u A R z + t * u A R w := by
    simp only [u, div_eq_mul_inv]
    ring
  simp only [column, hu]
  module

theorem column_injective {p q : E} (h : R < A) (hne : p ≠ q) :
    Function.Injective (column A R p q) := by
  have eq (t : ℝ) : column A R p q t = p + u A R t • (q - p) := by
    unfold column
    module
  intro z w he
  rw [eq, eq] at he
  exact u_injective h (smul_left_injective ℝ (sub_ne_zero.mpr hne.symm) (add_left_cancel he))

theorem column_continuous {a r t : T → ℝ} {p q : T → E}
    (ha : Continuous a) (hr : Continuous r) (ht : Continuous t)
    (hp : Continuous p) (hq : Continuous q) (h : ∀ i, r i < a i) :
    Continuous (fun i => column (a i) (r i) (p i) (q i) (t i)) := by
  have hu : Continuous (fun i => u (a i) (r i) (t i)) :=
    (ha.sub ht).div (ha.sub hr) (fun i => (sub_pos.mpr (h i)).ne')
  exact ((continuous_const.sub hu).smul hp).add (hu.smul hq)

/-! ## Positive radial coefficients and the first deformation -/

theorem coefficient_difference (h : R < A) (z : ℝ) :
    u A R z * R - (u A R z - 1) * A = z := by
  linarith only [u_mul h z]

theorem column_radial (A R z : ℝ) (s t : E) :
    column A R (A • s) (R • t) z =
      (u A R z * R) • t - ((u A R z - 1) * A) • s := by
  unfold column
  module

theorem column_over_zero (h : R < A) (s : E) (z : ℝ) :
    column A R (A • s) (R • s) z = z • s := by
  rw [column_radial, ← sub_smul, coefficient_difference h]

theorem positive_radial_eq {a b : ℝ} {s t : E} (ha : 0 < a) (hb : 0 < b)
    (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) :
    b • t = a • s ↔ b = a ∧ t = s := by
  constructor
  · intro he
    have e := congrArg norm he
    rw [norm_smul, norm_smul, hs, ht, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ha, abs_of_pos hb] at e
    rw [e] at he
    exact ⟨e, smul_right_injective E ha.ne' he⟩
  · rintro ⟨rfl, rfl⟩
    rfl

def blend (a b τ : ℝ) : ℝ := (1 - τ) * a + τ * b

theorem blend_pos {a b τ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) : 0 < blend a b τ := by
  rcases hτ.2.eq_or_lt with h | h
  · simpa [blend, h] using hb
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) ha) (mul_nonneg hτ.1 hb.le)

/-- Interpolate the positive radial coefficients while preserving their difference. -/
def radialDeformation (A R z τ : ℝ) (s t : E) : E :=
  blend (u A R z * R) (1 + z) τ • t - blend ((u A R z - 1) * A) 1 τ • s

theorem radial_start (A R z : ℝ) (s t : E) :
    radialDeformation A R z 0 s t = column A R (A • s) (R • t) z := by
  simp [radialDeformation, blend, column_radial]

theorem radial_end (A R z : ℝ) (s t : E) :
    radialDeformation A R z 1 s t = (1 + z) • t - s := by
  simp [radialDeformation, blend]

theorem radial_zero_iff {s t : E} {τ : ℝ} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    (h : R < A) (hr : 0 < R) (hz : z < R) (hl : -1 < z)
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    radialDeformation A R z τ s t = 0 ↔ z = 0 ∧ t = s := by
  have hu := u_gt_one h hz
  have ha := blend_pos (mul_pos (sub_pos.mpr hu) (hr.trans h)) zero_lt_one hτ
  have hb := blend_pos (mul_pos (zero_lt_one.trans hu) hr) (show 0 < 1 + z by linarith) hτ
  have he : blend (u A R z * R) (1 + z) τ - blend ((u A R z - 1) * A) 1 τ = z := by
    calc
      _ = (1 - τ) * (u A R z * R - (u A R z - 1) * A) + τ * z := by unfold blend; ring
      _ = z := by rw [coefficient_difference h]; ring
  unfold radialDeformation
  rw [sub_eq_zero, positive_radial_eq ha hb hs ht, ← sub_eq_zero, he]

theorem column_zero_iff {s t : E} (hs : ‖s‖ = 1) (ht : ‖t‖ = 1)
    (h : R < A) (hr : 0 < R) (hz : z < R) (hl : -1 < z) :
    column A R (A • s) (R • t) z = 0 ↔ z = 0 ∧ t = s := by
  rw [← radial_start]
  exact radial_zero_iff hs ht h hr hz hl ⟨le_rfl, zero_le_one⟩

theorem radial_continuous {a r z τ : T → ℝ} {s t : T → E}
    (ha : Continuous a) (hr : Continuous r) (hz : Continuous z) (hτ : Continuous τ)
    (hs : Continuous s) (ht : Continuous t) (h : ∀ i, r i < a i) :
    Continuous (fun i => radialDeformation (a i) (r i) (z i) (τ i) (s i) (t i)) := by
  have hu : Continuous (fun i => u (a i) (r i) (z i)) :=
    (ha.sub hz).div (ha.sub hr) (fun i => (sub_pos.mpr (h i)).ne')
  have hc : Continuous (fun _ : T => (1 : ℝ)) := continuous_const
  have hb := ((hc.sub hτ).mul (hu.mul hr)).add (hτ.mul (hc.add hz))
  have hd := ((hc.sub hτ).mul ((hu.sub hc).mul ha)).add (hτ.mul hc)
  exact (hb.smul ht).sub (hd.smul hs)

/-! ## Moving the chart origin -/

/-- The inverse chart `φ` has unit length. The parameter runs from one to zero. -/
def chartDeformation (φ : P → E) (x d : P) (z lam : ℝ) : E :=
  (1 + z) • φ (lam • x + d) - φ (lam • x)

theorem chart_start (φ : P → E) (A R z : ℝ) (x y : P) :
    chartDeformation φ x (y - x) z 1 = radialDeformation A R z 1 (φ x) (φ y) := by
  simp [chartDeformation, radial_end, add_comm x]

theorem chart_zero_iff {φ : P → E} (hi : Function.Injective φ) (hn : ∀ v, ‖φ v‖ = 1)
    (x d : P) (hl : -1 < z) (lam : ℝ) :
    chartDeformation φ x d z lam = 0 ↔ z = 0 ∧ d = 0 := by
  have hpos : 0 < 1 + z := by linarith
  unfold chartDeformation
  rw [sub_eq_zero, ← one_smul ℝ (φ (lam • x)), positive_radial_eq zero_lt_one hpos (hn _) (hn _),
    hi.eq_iff]
  simp

theorem chart_continuous {φ : P → E} {x d : T → P} {z lam : T → ℝ}
    (hφ : Continuous φ) (hx : Continuous x) (hd : Continuous d) (hz : Continuous z)
    (hl : Continuous lam) :
    Continuous (fun i => chartDeformation φ (x i) (d i) (z i) (lam i)) := by
  have hv := hl.smul hx
  exact ((continuous_const.add hz).smul (hφ.comp (hv.add hd))).sub (hφ.comp hv)

/-- The last map acts on the angular difference and the height alone. -/
def model (φ : P → E) (v : P × ℝ) : E := (1 + v.2) • φ v.1 - φ 0

theorem chart_end (φ : P → E) (x d : P) (z : ℝ) :
    chartDeformation φ x d z 0 = model φ (d, z) := by
  simp [chartDeformation, model]

omit [NormedSpace ℝ P] in
theorem model_zero (φ : P → E) : model φ (0, 0) = 0 := by
  simp [model]

omit [NormedSpace ℝ P] in
theorem model_injective {φ : P → E} (hi : Function.Injective φ) (hn : ∀ v, ‖φ v‖ = 1) :
    Set.InjOn (model φ) {v : P × ℝ | -1 < v.2} := by
  intro v hv w hw he
  change -1 < v.2 at hv
  change -1 < w.2 at hw
  have he' := congrArg (fun y : E => y + φ 0) he
  simp only [model, sub_add_cancel] at he'
  obtain ⟨he1, he2⟩ := (positive_radial_eq (show 0 < 1 + w.2 by linarith)
    (show 0 < 1 + v.2 by linarith) (hn w.1) (hn v.1)).mp he'
  exact Prod.ext (hi he2) (add_left_cancel he1)

/-! ## Four collinear points and the height graph -/

open AffineSubspace

theorem column_mem_line (A R z : ℝ) (p q : E) :
    column A R p q z ∈ line[ℝ, p, q] := by
  simpa only [column, AffineMap.lineMap_apply_module] using
    AffineMap.lineMap_mem_affineSpan_pair (u A R z) p q

/-- The two original hits and any two distinct further hits form a marked
quadrisecant. The exclusion only needs to hold on the local arc `K`. -/
theorem height_unique {K : Set E} {p q : E} {w : ℝ}
    (hK : ∀ Q : Set E, Q ⊆ K → Q.ncard = 4 → ¬ Collinear ℝ Q)
    (hp : p ∈ K) (hq : q ∈ K) (hne : p ≠ q) (h : R < A) (hz : z < R) (hw : w < R)
    (h₁ : column A R p q z ∈ K) (h₂ : column A R p q w ∈ K) : z = w := by
  have hi := column_injective h hne
  have far {t : ℝ} (ht : t < R) : column A R p q t ≠ p := by
    have e := hi.ne (ht.trans h).ne
    rw [column_far] at e
    exact e
  have near {t : ℝ} (ht : t < R) : column A R p q t ≠ q := by
    have e := hi.ne ht.ne
    rw [column_near h] at e
    exact e
  by_contra hd
  apply hK {column A R p q z, column A R p q w, p, q}
  · simp [Set.insert_subset_iff, hp, hq, h₁, h₂]
  · exact Set.ncard_eq_four.mpr ⟨_, _, _, _, hi.ne hd, far hz, near hz, far hw, near hw, hne, rfl⟩
  · exact collinear_insert_insert_of_mem_affineSpan_pair
      (column_mem_line A R z p q) (column_mem_line A R w p q)

/-- A compact set with at most one point per vertical fiber is the graph of
a continuous height function on a closed set. The projection may be empty. -/
theorem compact_graph [T2Space T] {S : Set (T × ℝ)} (hc : IsCompact S)
    (hu : ∀ i z w, (i, z) ∈ S → (i, w) ∈ S → z = w) :
    ∃ D : Set T, IsClosed D ∧ ∃ g : D → ℝ, Continuous g ∧
      S = Set.range (fun i : D => (i.val, g i)) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hc
  let π : S → T := fun v => v.val.1
  have hπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have hi : Function.Injective π := by
    rintro ⟨⟨i, z⟩, hz⟩ ⟨⟨j, w⟩, hw⟩ he
    change i = j at he
    subst j
    exact Subtype.ext (Prod.ext rfl (hu i z w hz hw))
  let D := Set.range π
  let e : S ≃ D := Equiv.ofInjective π hi
  have he : Continuous e := hπ.subtype_mk _
  let f : S ≃ₜ D := he.homeoOfEquivCompactToT2
  let g : D → ℝ := fun i => (f.symm i).val.2
  have hg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp f.symm.continuous)
  have pair (i : D) : (i.val, g i) = (f.symm i).val := by
    exact Prod.ext (congrArg Subtype.val (f.apply_symm_apply i).symm) rfl
  refine ⟨D, (isCompact_range hπ).isClosed, g, hg, ?_⟩
  ext v
  constructor
  · intro hv
    refine ⟨f ⟨v, hv⟩, ?_⟩
    exact (pair _).trans (congrArg Subtype.val (f.symm_apply_apply ⟨v, hv⟩))
  · rintro ⟨i, rfl⟩
    change (i.val, g i) ∈ S
    rw [pair]
    exact (f.symm i).property

/-- Exclusion of four hits makes the family of hits into a continuous graph.
Here `S` can be the full preimage of the knot in the restricted box, provided
the image of the box meets the knot only on the chosen arc `K`. -/
theorem secant_graph [T2Space T] {S : Set (T × ℝ)} {K : Set E}
    {a r : T → ℝ} {p q : T → E} (hc : IsCompact S)
    (hK : ∀ Q : Set E, Q ⊆ K → Q.ncard = 4 → ¬ Collinear ℝ Q)
    (hp : ∀ i, p i ∈ K) (hq : ∀ i, q i ∈ K) (hne : ∀ i, p i ≠ q i)
    (h : ∀ i, r i < a i)
    (hit : ∀ i z, (i, z) ∈ S → z < r i ∧ column (a i) (r i) (p i) (q i) z ∈ K) :
    ∃ D : Set T, IsClosed D ∧ ∃ g : D → ℝ, Continuous g ∧
      S = Set.range (fun i : D => (i.val, g i)) := by
  apply compact_graph hc
  intro i z w hz hw
  exact height_unique hK (hp i) (hq i) (hne i) (h i) (hit i z hz).1 (hit i w hw).1
    (hit i z hz).2 (hit i w hw).2

/-- A *single* open neighborhood of the zero-height locus avoids every hit
with absolute height at least `δ`. This gives the needed clearance from both caps. -/
theorem cap_clearance [T2Space T] {S : Set (T × ℝ)} (hc : IsCompact S)
    (hu : ∀ i z w, (i, z) ∈ S → (i, w) ∈ S → z = w) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : Set T, IsOpen U ∧ (∀ i, (i, (0 : ℝ)) ∈ S → i ∈ U) ∧
      ∀ i ∈ U, ∀ z, (i, z) ∈ S → |z| < δ := by
  let B : Set (T × ℝ) := {v | δ ≤ |v.2|}
  have hb : IsClosed B := isClosed_le continuous_const continuous_snd.abs
  refine ⟨(Prod.fst '' (S ∩ B))ᶜ,
    ((hc.inter_right hb).image continuous_fst).isClosed.isOpen_compl, ?_, ?_⟩
  · intro i hi
    rintro ⟨⟨j,z⟩, ⟨hz, hz'⟩, he⟩
    change j = i at he
    subst j
    change δ ≤ |z| at hz'
    rw [hu i z 0 hz hi, abs_zero] at hz'
    exact hd.not_ge hz'
  · intro i hi z hz
    exact lt_of_not_ge fun h => hi ⟨(i, z), ⟨hz, h⟩, rfl⟩

/-- The preimage of the closed knot `L` in the product with the closed
height interval. The local no-four assumption is imposed separately on `K`. -/
def boxHits (a r : T → ℝ) (p q : T → E) (η : ℝ) (L : Set E) : Set (T × ℝ) :=
  (Set.univ ×ˢ Set.Icc (-η) η) ∩
    (fun v : T × ℝ => column (a v.1) (r v.1) (p v.1) (q v.1) v.2) ⁻¹' L

/-- For a compact family of secants, the full inverse image of the knot
is a continuous graph. After shrinking the base about the zero-height
hits, the graph lies strictly within the middle half of the height interval. -/
theorem box_graph_and_clearance [T2Space T] [CompactSpace T]
    {K L : Set E} {η : ℝ} {a r : T → ℝ} {p q : T → E}
    (hL : IsClosed L) (hK : ∀ Q : Set E, Q ⊆ K → Q.ncard = 4 → ¬ Collinear ℝ Q)
    (ha : Continuous a) (hr : Continuous r) (hp : Continuous p) (hq : Continuous q)
    (hpK : ∀ i, p i ∈ K) (hqK : ∀ i, q i ∈ K) (hne : ∀ i, p i ≠ q i)
    (h : ∀ i, r i < a i) (hη : 0 < η) (hsmall : ∀ i, η < r i)
    (hlocal : ∀ i z, z ∈ Set.Icc (-η) η → column (a i) (r i) (p i) (q i) z ∈ L →
      column (a i) (r i) (p i) (q i) z ∈ K) :
    let S := boxHits a r p q η L
    (∃ D : Set T, IsClosed D ∧ ∃ g : D → ℝ, Continuous g ∧
      S = Set.range (fun i : D => (i.val, g i))) ∧
    ∃ U : Set T, IsOpen U ∧ (∀ i, (i, (0 : ℝ)) ∈ S → i ∈ U) ∧
      ∀ i ∈ U, ∀ z, (i, z) ∈ S → |z| < η / 2 := by
  let S := boxHits a r p q η L
  have hc : IsCompact S := by
    have hf : Continuous (fun v : T × ℝ => column (a v.1) (r v.1) (p v.1) (q v.1) v.2) :=
      column_continuous (ha.comp continuous_fst) (hr.comp continuous_fst) continuous_snd
        (hp.comp continuous_fst) (hq.comp continuous_fst) (fun v => h v.1)
    exact (isCompact_univ.prod isCompact_Icc).inter_right (hL.preimage hf)
  have hit (i : T) (z : ℝ) (hv : (i, z) ∈ S) :
      z < r i ∧ column (a i) (r i) (p i) (q i) z ∈ K :=
    ⟨lt_of_le_of_lt hv.1.2.2 (hsmall i), hlocal i z hv.1.2 hv.2⟩
  refine ⟨secant_graph hc hK hpK hqK hne h hit, cap_clearance hc ?_ (half_pos hη)⟩
  intro i z w hz hw
  exact height_unique hK (hpK i) (hqK i) (hne i) (h i) (hit i z hz).1 (hit i w hw).1
    (hit i z hz).2 (hit i w hw).2

end Quadrisecants.Secant

