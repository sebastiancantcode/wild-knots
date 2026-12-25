module

public import WildKnot.Exterior
public import WildKnot.TubeLiftWinding
public import Mathlib.Topology.TietzeExtension

@[expose] public section

/-!
# Auxiliary angular coordinates

The angular information alone can be constructed for every embedded circle.
We take it on a finite union of balls, or on the complement of the vertical
line at the two ends of the proposed obstruction. The latter coordinate may
be relabeled by an arbitrary homeomorphism of the circle. This treats both
orientations of the round endpoint.

The resulting objects record angular functions on neighborhoods. They are
not assertions that given neighborhoods are link exteriors.
-/

open Topology Filter Set

namespace WildKnot
noncomputable section

/-- Finite open and closed neighborhoods with the same centers and radii. -/
structure BallFamily where
  balls : Finset ((ℂ × ℝ) × ℝ)

namespace BallFamily

def inner (U : BallFamily) := ⋃ p ∈ U.balls, Metric.ball p.1 p.2
def outer (U : BallFamily) := ⋃ p ∈ U.balls, Metric.closedBall p.1 p.2

theorem inside (U : BallFamily) : U.inner ⊆ U.outer := by
  rintro x h
  obtain ⟨p,hp,hx⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion₂.mpr ⟨p,hp,Metric.ball_subset_closedBall hx⟩

theorem isOpen (U : BallFamily) : IsOpen U.inner :=
  isOpen_biUnion (fun _ _ => Metric.isOpen_ball)

theorem compact (U : BallFamily) : IsCompact U.outer :=
  U.balls.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)

/-- A simultaneous inner and outer cover with compact closure in the given open set. -/
theorem refine {K : Curves} {V : Set (ℂ × ℝ)} (hv : IsOpen V) (hk : range K ⊆ V) :
    ∃ U : BallFamily, range K ⊆ U.inner ∧ U.outer ⊆ V := by
  classical
  have h (x : Circle) : ∃ r > 0, Metric.closedBall (K x) r ⊆ V :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hv.mem_nhds (hk (mem_range_self x)))
  choose r hr hsub using h
  have hu : range K ⊆ ⋃ x, Metric.ball (K x) (r x) := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨x,Metric.mem_ball_self (hr x)⟩
  obtain ⟨s,hs⟩ := (isCompact_range K.continuous).elim_finite_subcover _
    (fun _ => Metric.isOpen_ball) hu
  refine ⟨⟨s.image (fun x => (K x,r x))⟩,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion₂.mpr ⟨(K x,r x), Finset.mem_image.mpr ⟨x,hx,rfl⟩, hxy⟩
  · intro y hy
    obtain ⟨p,hp,hpy⟩ := mem_iUnion₂.mp hy
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    exact hsub x hpy

end BallFamily

/-- An angular coordinate near a compact ball family, or on the complement of the
vertical line in a relabeling determined by the endpoint parametrization. -/
inductive AngularAxis where
  | localMap (s : BallFamily) (F : C(ℂ × ℝ,ℂ)) (safe : ∀ y ∈ s.outer, F y ≠ 0)
  | vertical (ρ : Circle ≃ₜ Circle)

namespace AngularAxis

def standard := vertical (Homeomorph.refl _)

def domain : AngularAxis → Set (ℂ × ℝ)
  | localMap s _ _ => s.inner
  | vertical _ => {p | p.1 ≠ 0}

theorem isOpen (q : AngularAxis) : IsOpen q.domain := by
  cases q with
  | localMap s _ _ => exact s.isOpen
  | vertical _ => exact isOpen_ne_fun continuous_fst continuous_const

/-- A total version of 'Standard.phase', only used on nonzero inputs. -/
def direction (z : ℂ) : Circle := by
  classical
  exact if h : z ≠ 0 then Standard.phase z h else 1

theorem dir_eq {z : ℂ} (h : z ≠ 0) : direction z = Standard.phase z h := by
  simp [direction,h]

theorem dir_cont {z : ℂ} (h : z ≠ 0) : ContinuousAt direction z := by
  apply IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr
  have hc : ContinuousAt (fun w : ℂ => w / (‖w‖ : ℂ)) z :=
    continuousAt_id.div ((Complex.continuous_ofReal.comp continuous_id.norm).continuousAt)
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))
  apply hc.congr
  filter_upwards [continuousAt_id.eventually_ne h] with w hw
  change w / (‖w‖ : ℂ) = (direction w).val
  rw [dir_eq (show w ≠ 0 from hw)]
  rfl

@[simp] theorem dir_coe (x : Circle) : direction x.val = x := by
  rw [dir_eq (Circle.coe_ne_zero x)]
  exact Standard.phase_unique one_pos _ (Circle.coe_ne_zero x) (by simp)

def angle : AngularAxis → ℂ × ℝ → Angle
  | localMap _ F _, p => Placement.param (direction (F p))
  | vertical ρ, p => Placement.param (ρ (direction p.1))

theorem continuousAt (q : AngularAxis) {p} (hp : p ∈ q.domain) : ContinuousAt q.angle p := by
  cases q with
  | localMap s F hs =>
    exact Placement.param.continuous.continuousAt.comp
      ((dir_cont (hs p (s.inside hp))).comp F.continuous.continuousAt)
  | vertical ρ =>
    exact Placement.param.continuous.continuousAt.comp
      (ρ.continuous.continuousAt.comp ((dir_cont hp).comp continuousAt_fst))

/-- Winding one is witnessed by a continuous periodic angle correction. -/
def valid (K : Curves) (q : AngularAxis) : Prop :=
  range K ⊆ q.domain ∧ ∃ f : C(Circle,ℝ),
    ∀ x, q.angle (K x) = Placement.param x + (f x : Angle)

theorem exists_exact (K : Curves) (hK : IsEmbedding K) :
    ∃ q : AngularAxis, range K ⊆ q.domain ∧ ∀ x, q.angle (K x) = Placement.param x := by
  let : TietzeExtension ℂ := .of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension' (K.continuous.isClosedEmbedding hK.injective)
    (⟨Subtype.val,continuous_subtypeVal⟩ : C(Circle,ℂ))
  have eq (x : Circle) : F (K x) = x.val := congrFun hF x
  have hs : range K ⊆ {p | F p ≠ 0} := by
    rintro _ ⟨x,rfl⟩
    change F (K x) ≠ 0
    exact (eq x).symm ▸ Circle.coe_ne_zero x
  obtain ⟨s,hk,hv⟩ := BallFamily.refine (isOpen_ne_fun F.continuous continuous_const) hs
  refine ⟨localMap s F (fun _ h => hv h), hk, fun x => ?_⟩
  simp [angle,eq]

theorem exists_valid (K : Curves) (hK : IsEmbedding K) : ∃ q, valid K q := by
  obtain ⟨q,hs,he⟩ := exists_exact K hK
  exact ⟨q,hs,0,by simp [he]⟩


def halfTurn : Angle := ((1/2 : ℝ) : Angle)

theorem zero_ne_half : (0 : Angle) ≠ halfTurn := by
  have h : ‖halfTurn‖ = |(1/2 : ℝ)| :=
    (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by norm_num)
  intro e
  rw [← e,norm_zero] at h
  norm_num at h

def representative (u : Angle) := (AddCircle.equivIco (1:ℝ) (1/2) u).val

theorem representative_cont {u : Angle} (h : u ≠ halfTurn) :
    ContinuousAt representative u :=
  continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIco _ _ h)

@[simp] theorem representative_coe (u : Angle) : (representative u : Angle) = u :=
  AddCircle.coe_equivIco

/-- The validity of a fixed axis is open in the compact-open topology. -/
theorem stable {K : Curves} {q : AngularAxis} (hv : valid K q) :
    ∀ᶠ L in 𝓝 K, valid L q := by
  obtain ⟨hs,f,hf⟩ := hv
  let T (L : Curves) (x : Circle) := q.angle (L x) - q.angle (K x)
  have h : ∀ᶠ L in 𝓝 K, ∀ x ∈ (Set.univ : Set Circle), L x ∈ q.domain ∧ T L x ≠ halfTurn := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have he : ContinuousAt (fun p : Curves × Circle => p.1 p.2) (K,x) :=
      continuous_eval.continuousAt
    have hk : ContinuousAt (fun p : Curves × Circle => K p.2) (K,x) :=
      (K.continuous.comp continuous_snd).continuousAt
    have hc := q.continuousAt (hs (mem_range_self x))
    have hd : ContinuousAt (fun p : Curves × Circle => T p.1 p.2) (K,x) :=
      (hc.comp_of_eq he rfl).sub (hc.comp_of_eq hk rfl)
    exact (he.tendsto.eventually (q.isOpen.eventually_mem (hs (mem_range_self x)))).and
      (hd.eventually_ne (by simpa [T] using zero_ne_half))
  filter_upwards [h] with L hL
  have hm (x : Circle) := (hL x (mem_univ _)).1
  have hc : Continuous (fun x => representative (T L x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (representative_cont (hL x (mem_univ _)).2).comp
      (((q.continuousAt (hm x)).comp L.continuous.continuousAt).sub
        ((q.continuousAt (hs (mem_range_self x))).comp K.continuous.continuousAt))
  refine ⟨range_subset_iff.mpr hm, f + ⟨_,hc⟩,fun x => ?_⟩
  change q.angle (L x) = Placement.param x + ((f x + representative (T L x) : ℝ) : Angle)
  rw [AddCircle.coe_add, representative_coe, ← add_assoc, ← hf]
  exact (add_sub_cancel _ _).symm

theorem cover (K : Curves) (hK : IsEmbedding K) :
    ∃ q, ∀ᶠ L in 𝓝 K, valid L q := by
  obtain ⟨q,hq⟩ := exists_valid K hK
  exact ⟨q,stable hq⟩

/-- One uniformly bounded gauge on a compact neighborhood, independent of
the exponent subsequently used in the completed coefficient system. -/
theorem common {K : Curves} (he : IsEmbedding K) {q p : AngularAxis}
    (hq : valid K q) (hp : valid K p) :
    ∃ (s : BallFamily) (g : C(s.outer,ℝ)) (B : ℝ),
      range K ⊆ s.inner ∧ s.outer ⊆ q.domain ∩ p.domain ∧
      ∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle) := by
  obtain ⟨sq,fq,eq⟩ := hq
  obtain ⟨sp,fp,ep⟩ := hp
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension' (K.continuous.isClosedEmbedding he.injective)
    (fq - fp)
  let d (x : ℂ × ℝ) := q.angle x - p.angle x - (F x : Angle)
  have hd (x) (h : x ∈ q.domain ∩ p.domain) : ContinuousAt d x :=
    ((q.continuousAt h.1).sub (p.continuousAt h.2)).sub
      (((AddCircle.continuous_mk' _).comp F.continuous).continuousAt)
  have hz (x : Circle) : d (K x) = 0 := by
    have key : F (K x) = fq x - fp x := congrFun hF x
    unfold d
    rw [key,eq,ep,AddCircle.coe_sub]
    abel
  let V := {y | y ∈ q.domain ∩ p.domain ∧ d y ≠ halfTurn}
  have hv : range K ⊆ interior V := by
    rintro _ ⟨x,rfl⟩
    have hm : K x ∈ q.domain ∩ p.domain := ⟨sq (mem_range_self _),sp (mem_range_self _)⟩
    rw [mem_interior_iff_mem_nhds]
    exact ((q.isOpen.inter p.isOpen).eventually_mem hm).and
      ((hd _ hm).eventually_ne (by rw [hz]; exact zero_ne_half))
  obtain ⟨s,hs,hu⟩ := BallFamily.refine isOpen_interior hv
  have H : s.outer ⊆ V := hu.trans interior_subset
  have hc : Continuous (fun y : s.outer => representative (d y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (representative_cont (H y.property).2).comp_of_eq
      ((hd _ (H y.property).1).comp continuousAt_subtypeVal) rfl
  let g : C(s.outer,ℝ) := ⟨fun y => F y + representative (d y),
    (F.continuous.comp continuous_subtypeVal).add hc⟩
  let : CompactSpace s.outer := isCompact_iff_compactSpace.mp s.compact
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn g.continuous.continuousOn
  refine ⟨s,g,B,hs,fun _ h => (H h).1, fun y => ⟨hB _ (mem_univ _),?_⟩⟩
  change q.angle y = p.angle y + ((F y + representative (d y) : ℝ) : Angle)
  rw [AddCircle.coe_add,representative_coe]
  unfold d
  abel

theorem standard_chart (x : Angle × Standard.Disk) :
    Standard.chart x ∈ standard.domain ∧ standard.angle (Standard.chart x) = x.1 := by
  have h : (Standard.chart x).1 ≠ 0 := by
    apply norm_pos_iff.mp
    rw [Standard.norm_chart]
    exact Standard.radius_pos _
  refine ⟨h,?_⟩
  change Placement.param (direction (Standard.chart x).1) = x.1
  rw [dir_eq h,Standard.phase_unique (Standard.radius_pos x.2)
    (Placement.param.symm x.1) h rfl,Homeomorph.apply_symm_apply]

theorem branch {P : TubeLift.Tube} {θ : ℕ → TubeLift.Framing} {u : ℕ → TubeLift.Stage}
    {K : Curves} (h : (TubeLift.placement P θ).scheme.Branch u K) :
    valid K standard := by
  have hw := TubeLift.limit_winds h 0
  have e : u 0 = TubeLift.start := h.start
  rw [e] at hw
  obtain ⟨q,f,hq,hf,_⟩ := hw
  refine ⟨?_,f,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [← hq]
    exact (standard_chart _).1
  · intro x
    rw [← hq]
    exact (standard_chart _).2.trans (hf x)

/-- Factor any embedding with round image by a homeomorphism of the domain,
without assuming an orientation. -/
theorem round_parameter {L : Curves} (he : IsEmbedding L) (hr : range L = range roundCircle) :
    ∃ ρ : Circle ≃ₜ Circle, ∀ x, L x = roundCircle (ρ x) := by
  have hx (x : Circle) : ∃ y, roundCircle y = L x := by
    change L x ∈ range roundCircle
    rw [← hr]
    exact mem_range_self _
  choose f hf using hx
  have hc : Continuous f := round_embedding.isInducing.continuous_iff.mpr
    (by rw [show roundCircle ∘ f = ⇑L from funext hf]; exact L.continuous)
  have hb : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact he.injective ((hf x).symm.trans ((congrArg roundCircle hxy).trans (hf y)))
    · intro y
      have h : roundCircle y ∈ range L := by rw [hr]; exact mem_range_self _
      obtain ⟨x,hx⟩ := h
      exact ⟨x,round_embedding.injective ((hf x).trans hx)⟩
  let e := Equiv.ofBijective f hb
  have h : Continuous e := hc
  exact ⟨h.homeoOfEquivCompactToT2,fun x => (hf x).symm⟩

theorem round {L : Curves} (he : IsEmbedding L) (hr : range L = range roundCircle) :
    ∃ ρ, valid L (vertical ρ) := by
  obtain ⟨ρ,hρ⟩ := round_parameter he hr
  refine ⟨ρ.symm,?_,0,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [hρ]
    exact Circle.coe_ne_zero _
  · intro x
    rw [hρ]
    change Placement.param (ρ.symm (direction (ρ x).val)) =
      Placement.param x + ((0 : ℝ) : Angle)
    simp

end AngularAxis
end
end WildKnot
