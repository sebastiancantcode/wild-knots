import Quadrisecants.Opening
import Quadrisecants.Realize
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# From a tracked angular opening to an ambient height change

The parameter space can be any compact chart portion of the tracked arc.
Only the radius needs to extend continuously across the center. Restricting
to a closed positive-radius band proves that taking the closure of the
angular data adds no prescriptions at positive radius.
-/

noncomputable section
namespace Quadrisecants.OpeningData

open Set Filter Realize
open scoped Topology

variable {T : Type*} [TopologicalSpace T] {R ε : ℝ}

/-- The opening size and width vary only with the horizontal coordinate. -/
structure Profile (ε : ℝ) where
  a : Coord → ℝ
  δ : Coord → ℝ
  continuous_a : Continuous a
  continuous_δ : Continuous δ
  size : ∀ x, 0 ≤ a x ∧ a x < 1
  width : ∀ x, 0 ≤ δ x ∧ δ x ≤ 1
  ends : ∀ x : Coord, |(x : ℝ)| = 1 → a x = 0
  small : ∀ x, 2 * a x ≤ ε

def positive (r : T → Height.Segment 0 R) : Set T := {t | 0 < (r t : ℝ)}

/-- The injectivity assumption concerns only the old spatial coordinates.
Labels need no continuity. A local side condition at each contact controls
them where the scalar formula actually uses them. -/
structure Track (T : Type*) [TopologicalSpace T] (R ε : ℝ) where
  profile : Profile ε
  x : T → Coord
  r : T → Height.Segment 0 R
  y : T → Coord
  label : T → Coord
  continuous_r : Continuous r
  continuous_x : ContinuousOn x (positive r)
  continuous_y : ContinuousOn y (positive r)
  below : ∀ t ∈ positive r, (r t : ℝ) < R
  embedded : InjOn (fun t => ((x t, r t), y t)) (positive r)
  side : ∀ t ∈ positive r, profile.δ (x t) = 0 → (y t : ℝ) = 0 →
    0 < profile.a (x t) → ∃ s, (s = 1 ∨ s = -1) ∧
      ∀ᶠ u in 𝓝[positive r] t, Opening.OnSide s (profile.δ (x u)) (label u) (y u)

namespace Track

variable (c : Track T R ε)

def base (t : T) : Base R := (c.x t, c.r t)

def opened (t : T) : Coord :=
  ⟨Opening.value (c.profile.a (c.x t)) (c.profile.δ (c.x t)) (c.label t) (c.y t),
    Opening.value_mem_Icc (c.profile.size _).1 (c.profile.size _).2 (c.profile.width _).2
      (abs_le.mpr (c.label t).property) (c.y t).property⟩

theorem coe_opened (t : T) : (c.opened t : ℝ) =
    Opening.value (c.profile.a (c.x t)) (c.profile.δ (c.x t)) (c.label t) (c.y t) := rfl

def point (t : T) : Datum R := (c.base t, c.y t, c.opened t)

/-- Allow all angular limits, even if there is no unique direction at zero. -/
def data : Set (Datum R) := closure (range c.point)

theorem continuousOn_opened : ContinuousOn c.opened (positive c.r) := by
  have hc : ContinuousOn (fun t => (c.opened t : ℝ)) (positive c.r) :=
    Opening.continuousOn_value_taper (L := fun t => (c.label t : ℝ))
      (c.profile.continuous_a.comp_continuousOn c.continuous_x)
      (c.profile.continuous_δ.comp_continuousOn c.continuous_x)
      (continuous_subtype_val.comp_continuousOn c.continuous_y)
      (fun _ _ => (c.profile.width _).1) (fun _ _ => (c.profile.size _).1)
      (fun t _ => abs_le.mpr (c.label t).property) (fun t _ => abs_le.mpr (c.y t).property) c.side
  rw [continuousOn_iff_continuous_domRestrict] at hc ⊢
  exact hc.subtype_mk _

theorem continuousOn_point : ContinuousOn c.point (positive c.r) :=
  (c.continuous_x.prodMk c.continuous_r.continuousOn).prodMk
    (c.continuous_y.prodMk c.continuousOn_opened)

theorem mem_data (t : T) : (c.base t, c.y t, c.opened t) ∈ c.data :=
  subset_closure (mem_range_self t)

/-- With positive size on the contact set, a pair in the same horizontal
fiber remains coincident exactly when the old heights coincide and its
labels agree if the point is a contact. -/
theorem opened_eq_iff {t u : T} (hx : c.x t = c.x u)
    (hp : c.profile.δ (c.x t) = 0 → 0 < c.profile.a (c.x t)) :
    c.opened t = c.opened u ↔ c.y t = c.y u ∧
      (c.profile.δ (c.x t) = 0 → (c.y t : ℝ) = 0 → c.label t = c.label u) := by
  rw [Subtype.ext_iff, coe_opened, coe_opened, ← hx]
  rw [Opening.value_eq_iff (c.profile.size _).1 (c.profile.size _).2
    (c.profile.width _).1 hp (abs_le.mpr (c.label t).property) (abs_le.mpr (c.label u).property)]
  simp only [Subtype.ext_iff]

theorem opened_eq_iff_taper {t u : T} (hx : c.x t = c.x u) :
    c.opened t = c.opened u ↔ c.y t = c.y u ∧
      (c.profile.δ (c.x t) = 0 → (c.y t : ℝ) = 0 → 0 < c.profile.a (c.x t) →
        c.label t = c.label u) := by
  rw [Subtype.ext_iff, coe_opened, coe_opened, ← hx]
  rw [Opening.value_eq_iff_taper (c.profile.size _).1 (c.profile.size _).2
    (c.profile.width _).1 (abs_le.mpr (c.label t).property) (abs_le.mpr (c.label u).property)]
  simp only [Subtype.ext_iff]

variable [CompactSpace T]

/-- Near a positive-radius limit point the relevant parameters all lie
in a compact band bounded away from zero, where the graph is continuous. -/
theorem exists_of_mem {b : Base R} {y z : Coord} (h : (b,y,z) ∈ c.data)
    (hr : 0 < (b.2 : ℝ)) :
    ∃ t ∈ positive c.r, c.base t = b ∧ c.y t = y ∧ c.opened t = z := by
  let S := {t | (b.2 : ℝ) / 2 ≤ (c.r t : ℝ)}
  let U := {d : Datum R | (b.2 : ℝ) / 2 < (d.1.2 : ℝ)}
  have hS : IsCompact S := (isClosed_le continuous_const c.continuous_r.subtype_val).isCompact
  have hs : S ⊆ positive c.r := fun _ ht => (half_pos hr).trans_le ht
  have hc := (hS.image_of_continuousOn (c.continuousOn_point.mono hs)).isClosed
  have hu : IsOpen U := isOpen_lt continuous_const continuous_fst.snd.subtype_val
  have hi : range c.point ∩ U ⊆ c.point '' S := by
    rintro _ ⟨⟨t,rfl⟩,ht⟩
    change (b.2 : ℝ) / 2 < (c.r t : ℝ) at ht
    exact ⟨t,ht.le,rfl⟩
  have hm : (b,y,z) ∈ c.point '' S :=
    closure_minimal hi hc (hu.closure_inter ⟨h,half_lt_self hr⟩)
  obtain ⟨t,ht,he⟩ := hm
  exact ⟨t,hs ht,congrArg Prod.fst he,congrArg (fun d => d.2.1) he,
    congrArg (fun d => d.2.2) he⟩

private theorem scalar {b : Base R} {y z : Coord} (h : (b,y,z) ∈ c.data)
    (hr : 0 < (b.2 : ℝ)) :
    (b.2 : ℝ) < R ∧ ∃ σ : Coord, (z : ℝ) =
      Opening.value (c.profile.a b.1) (c.profile.δ b.1) σ y := by
  obtain ⟨t,ht,rfl,rfl,rfl⟩ := c.exists_of_mem h hr
  exact ⟨c.below t ht,c.label t,rfl⟩

/-- All six clauses of the physical realization criterion follow from
scalar opening estimates, local sidedness and old spatial injectivity. -/
theorem admissible : Admissible c.data ε := by
  refine ⟨isClosed_closure.isCompact, ?_, ?_, ?_, ?_, ?_⟩
  · intro b y z z' h h' hr
    obtain ⟨t,ht,hb,hy,hz⟩ := c.exists_of_mem h hr
    obtain ⟨u,hu,hb',hy',hz'⟩ := c.exists_of_mem h' hr
    have he := c.embedded ht hu (Prod.ext (hb.trans hb'.symm) (hy.trans hy'.symm))
    exact hz.symm.trans ((congrArg c.opened he).trans hz')
  · intro b y z y' z' h h' hr hy
    obtain ⟨_,σ,hz⟩ := c.scalar h hr
    obtain ⟨_,τ,hz'⟩ := c.scalar h' hr
    change (z : ℝ) < z'
    rw [hz,hz']
    exact Opening.value_lt_value (c.profile.size _).1 (c.profile.size _).2
      (abs_le.mpr σ.property) (abs_le.mpr τ.property) hy
  · intro b y z h hr hf
    obtain ⟨hlt,σ,hz⟩ := c.scalar h hr
    apply Subtype.ext
    rw [hz]
    rcases hf with hx | hout | hy
    · rw [c.profile.ends _ hx, Opening.value_zero]
    · exact (hlt.ne hout).elim
    rcases le_total 0 (y : ℝ) with hp | hn
    · rw [abs_of_nonneg hp] at hy
      rw [hy, Opening.value_top (c.profile.width _).2]
    rw [abs_of_nonpos hn] at hy
    rw [show (y : ℝ) = -1 by linarith only [hy], Opening.value_bottom (c.profile.width _).2]
  · intro b y z h hr hy
    obtain ⟨_,σ,hz⟩ := c.scalar h hr
    rw [hz,abs_lt]
    exact Opening.value_mem_Ioo (c.profile.size _).1 (c.profile.size _).2
      (c.profile.width _).2 (abs_le.mpr σ.property) (abs_lt.mp hy)
  · intro b y z h hr
    obtain ⟨_,σ,hz⟩ := c.scalar h hr
    rw [hz]
    exact (Opening.abs_value_sub_le (c.profile.size _).1 (abs_le.mpr σ.property)
      (abs_le.mpr y.property)).trans (c.profile.small _)

/-- The ambient homeomorphism sends each physical height `r*y` to
`r*opened`, with both equal to zero at the center. -/
theorem realize (hR : 0 ≤ R) (hε : 0 ≤ ε) :
    ∃ H : Box R ≃ₜ Box R, Realizes c.data ε H ∧
      ∀ t, H (c.base t,scale (c.base t) (c.y t)) =
        (c.base t,scale (c.base t) (c.opened t)) := by
  obtain ⟨H,hH⟩ := Realize.realize hR hε c.admissible
  exact ⟨H,hH,fun t => hH.prescribed (c.mem_data t)⟩

end Track

section Paths

open Metric
open scoped Classical

variable {η : ℝ}

/-- Concrete choice for the chart. The product metric is the max metric,
so the vertical distance on a single horizontal fiber is exactly `|y|`. -/
def profileOf (P : Set (ℝ × ℝ)) (hη : 0 < η) (hη' : η < 1 / 2) : Profile (2 * η) where
  a x := η * (1 - |(x : ℝ)|)
  δ x := min 1 (infDist ((x : ℝ), 0) P)
  continuous_a := continuous_const.mul (continuous_const.sub continuous_subtype_val.abs)
  continuous_δ := continuous_const.inf ((continuous_infDist_pt P).comp
    (continuous_subtype_val.prodMk continuous_const))
  size x := ⟨mul_nonneg hη.le (sub_nonneg.mpr (abs_le.mpr x.property)),
    (mul_le_of_le_one_right hη.le (sub_le_self _ (abs_nonneg _))).trans_lt (by linarith)⟩
  width _ := ⟨le_min zero_le_one infDist_nonneg, min_le_left _ _⟩
  ends x hx := by rw [hx,sub_self,mul_zero]
  small _ := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hη.le (sub_le_self _ (abs_nonneg _))) (by linarith)

variable {P : Set (ℝ × ℝ)} (hη : 0 < η) (hη' : η < 1 / 2)

theorem width_eq_zero_iff (hP : IsCompact P) (hne : P.Nonempty) (x : Coord) :
    (profileOf P hη hη').δ x = 0 ↔ ((x : ℝ), 0) ∈ P := by
  change min 1 (infDist ((x : ℝ), 0) P) = 0 ↔ _
  rw [hP.isClosed.mem_iff_infDist_zero hne]
  rcases le_total (infDist ((x : ℝ), 0) P) 1 with h | h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  exact iff_of_false one_ne_zero (by linarith)

theorem width_le_abs {x y : Coord} (hp : ((x : ℝ), (y : ℝ)) ∈ P) :
    (profileOf P hη hη').δ x ≤ |(y : ℝ)| := by
  apply (min_le_right _ _).trans
  apply (infDist_le_dist_of_mem hp).trans
  simp [Prod.dist_eq,Real.dist_eq,abs_nonneg]

/-- A continuous amplitude mask. Setting it to zero at a fold tip
allows the two side labels to meet there. -/
structure Mask where
  val : Coord → ℝ
  cont : Continuous val
  bounds : ∀ x, val x ∈ Icc 0 1

namespace Mask

def full : Mask where
  val _ := 1
  cont := continuous_const
  bounds _ := ⟨zero_le_one,le_rfl⟩

def tip (z : Coord) : Mask where
  val x := min 1 |(x : ℝ) - z|
  cont := continuous_const.inf (continuous_subtype_val.sub continuous_const).abs
  bounds _ := ⟨le_min zero_le_one (abs_nonneg _),min_le_left _ _⟩

@[simp] theorem tip_pos {x z : Coord} : 0 < (tip z).val x ↔ x ≠ z := by
  simp [tip,lt_min_iff,abs_pos,sub_ne_zero,Subtype.ext_iff]

def profile (m : Mask) (P : Set (ℝ × ℝ)) (hη : 0 < η) (hη' : η < 1 / 2) :
    Profile (2 * η) :=
  let u := profileOf P hη hη'
  { u with
    a := fun x => m.val x * u.a x
    continuous_a := m.cont.mul u.continuous_a
    size := fun x => ⟨mul_nonneg (m.bounds x).1 (u.size x).1,
      (mul_le_of_le_one_left (u.size x).1 (m.bounds x).2).trans_lt (u.size x).2⟩
    ends := fun x hx => by rw [u.ends x hx, mul_zero]
    small := fun x => (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (u.size x).1 (m.bounds x).2) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (u.small x) }

end Mask

/-- The two open parameter neighborhoods of contact visits in the
tracked chart. The set `P` is the union of the two compact path pieces. -/
structure Paths (T : Type*) [TopologicalSpace T] (R : ℝ) where
  x : T → Coord
  r : T → Height.Segment 0 R
  y : T → Coord
  continuous_r : Continuous r
  continuous_x : ContinuousOn x (positive r)
  continuous_y : ContinuousOn y (positive r)
  below : ∀ t ∈ positive r, (r t : ℝ) < R
  embedded : InjOn (fun t => ((x t, r t), y t)) (positive r)
  P : Set (ℝ × ℝ)
  compact : IsCompact P
  nonempty : P.Nonempty
  inside : ∀ x : Coord, ((x : ℝ),0) ∈ P → |(x : ℝ)| < 1
  mask : Mask := Mask.full
  U : Set T
  V : Set T
  up_open : IsOpen U
  down_open : IsOpen V
  separate : Disjoint U V
  cover : ∀ t ∈ positive r, ((x t : ℝ),0) ∈ P → (y t : ℝ) = 0 →
    0 < mask.val (x t) → t ∈ U ∨ t ∈ V
  up : ∀ t ∈ U, ((x t : ℝ),(y t : ℝ)) ∈ P ∧ 0 ≤ (y t : ℝ)
  down : ∀ t ∈ V, ((x t : ℝ),(y t : ℝ)) ∈ P ∧ (y t : ℝ) ≤ 0

namespace Paths

variable (p : Paths T R)

def label (t : T) : Coord :=
  if t ∈ p.U then ⟨1,by simp⟩ else ⟨-1,by simp⟩

/-- Generate the scalar opening and its labels directly from the two
path neighborhoods. No continuity of angular values at radius zero is used. -/
def track (hη : 0 < η) (hη' : η < 1 / 2) : Track T R (2 * η) where
  profile := p.mask.profile p.P hη hη'
  x := p.x
  r := p.r
  y := p.y
  label := p.label
  continuous_r := p.continuous_r
  continuous_x := p.continuous_x
  continuous_y := p.continuous_y
  below := p.below
  embedded := p.embedded
  side := by
    intro t ht hd hy hpos
    have hm : 0 < p.mask.val (p.x t) :=
      pos_of_mul_pos_left hpos ((profileOf p.P hη hη').size _).1
    have hc := (width_eq_zero_iff hη hη' p.compact p.nonempty (p.x t)).mp hd
    rcases p.cover t ht hc hy hm with hu | hv
    · refine ⟨1,.inl rfl,?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (p.up_open.mem_nhds hu)] with u h
      obtain ⟨hm,hs⟩ := p.up u h
      exact ⟨by simpa only [one_mul] using hs, width_le_abs hη hη' hm,
        fun _ => by simp [label,h]⟩
    refine ⟨-1,.inr rfl,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (p.down_open.mem_nhds hv)] with u h
    obtain ⟨hm,hs⟩ := p.down u h
    have hn := Set.disjoint_left.mp p.separate.symm h
    exact ⟨by simpa using hs, width_le_abs hη hη' hm, fun _ => by simp [label,hn]⟩

theorem size_pos (x : Coord) (hx : ((x : ℝ),0) ∈ p.P) :
    (0 : ℝ) < (profileOf p.P hη hη').a x :=
  mul_pos hη (sub_pos.mpr (p.inside x hx))

theorem active_iff (x : Coord) (hx : ((x : ℝ),0) ∈ p.P) :
    0 < (p.mask.profile p.P hη hη').a x ↔ 0 < p.mask.val x :=
  ⟨fun h => pos_of_mul_pos_left h ((profileOf p.P hη hη').size _).1,
    fun h => mul_pos h (p.size_pos hη hη' x hx)⟩

private theorem label_eq_iff {t u : T} :
    p.label t = p.label u ↔ (t ∈ p.U ↔ u ∈ p.U) := by
  by_cases ht : t ∈ p.U <;> by_cases hu : u ∈ p.U <;>
    simp [label,ht,hu,Subtype.ext_iff] <;> linarith

/-- No new angular coincidence is created. A coincident pair disappears
exactly at a contact where its visits have different side assignments. -/
theorem angular_eq_iff {t u : T} :
    (p.x t, (p.track hη hη').opened t) = (p.x u, (p.track hη hη').opened u) ↔
    (p.x t, p.y t) = (p.x u, p.y u) ∧
      (((p.x t : ℝ),0) ∈ p.P → (p.y t : ℝ) = 0 → 0 < p.mask.val (p.x t) →
        (t ∈ p.U ↔ u ∈ p.U)) := by
  rw [Prod.mk.injEq, Prod.mk.injEq, and_assoc]
  refine and_congr_right fun hx => ?_
  have hd := width_eq_zero_iff hη hη' p.compact p.nonempty (p.x t)
  have he := (p.track hη hη').opened_eq_iff_taper (t := t) (u := u) hx
  refine he.trans ?_
  change (p.y t = p.y u ∧ ((profileOf p.P hη hη').δ (p.x t) = 0 → (p.y t : ℝ) = 0 →
    0 < (p.mask.profile p.P hη hη').a (p.x t) → p.label t = p.label u)) ↔ _
  rw [hd,p.label_eq_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h hp hy ha
    exact h hp hy ((p.active_iff hη hη' _ hp).mpr ha)
  · intro h hp hy ha
    exact h hp hy ((p.active_iff hη hη' _ hp).mp ha)

/-- Two visits from opposite neighborhoods to a common contact receive
strictly ordered new angular heights. -/
theorem split {t u : T} (ht : t ∈ p.V) (hu : u ∈ p.U) (hx : p.x t = p.x u)
    (hy : (p.y t : ℝ) = 0) (hy' : (p.y u : ℝ) = 0) (hm : 0 < p.mask.val (p.x t)) :
    (p.track hη hη').opened t < (p.track hη hη').opened u := by
  have hc := (p.down t ht).1
  rw [hy] at hc
  have hd := (width_eq_zero_iff hη hη' p.compact p.nonempty _).mpr hc
  have hl : (p.label t : ℝ) = -1 := by
    simp [label,Set.disjoint_left.mp p.separate.symm ht]
  have hh : (p.label u : ℝ) = 1 := by simp [label,hu]
  change ((p.track hη hη').opened t : ℝ) < (p.track hη hη').opened u
  rw [Track.coe_opened,Track.coe_opened]
  dsimp only [track]
  change (p.mask.profile p.P hη hη').δ (p.x t) = 0 at hd
  rw [← hx,hd,hl,hh,hy,hy']
  exact (Opening.split_contact ((p.active_iff hη hη' _ hc).mpr hm)).2.2

/-- Realize the concrete opening on a compact track. The formula for
physical heights also holds at radius zero without dividing by it. -/
theorem realize [CompactSpace T] (hR : 0 ≤ R) :
    ∃ H : Box R ≃ₜ Box R, Realizes (p.track hη hη').data (2 * η) H ∧
      ∀ t (w : Level R), (w : ℝ) = (p.r t : ℝ) * p.y t →
        ((H ((p.x t,p.r t),w)).2 : ℝ) = (p.r t : ℝ) * (p.track hη hη').opened t := by
  obtain ⟨H,hH,hact⟩ := (p.track hη hη').realize hR (by linarith)
  refine ⟨H,hH,fun t w hw => ?_⟩
  have he : w = scale (p.x t,p.r t) (p.y t) := Subtype.ext hw
  rw [he]
  exact congrArg (fun z : Box R => (z.2 : ℝ)) (hact t)

end Paths
end Paths
end Quadrisecants.OpeningData
