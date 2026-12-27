module

public import Simple.Axis
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Angular coordinates near compact embeddings in real vector spaces. -/

open Topology Filter Set
namespace WildKnot.Charts
noncomputable section
/-- Finite open and closed neighborhoods with the same centers and radii. -/
structure BallFamily (E : Type) where
  balls : Finset (E × ℝ)

namespace BallFamily

variable {N E : Type} [TopologicalSpace N] [CompactSpace N] [NormedAddCommGroup E]

def inner (U : BallFamily E) := ⋃ p ∈ U.balls, Metric.ball p.1 p.2
def outer (U : BallFamily E) := ⋃ p ∈ U.balls, Metric.closedBall p.1 p.2

theorem inside (U : BallFamily E) : U.inner ⊆ U.outer := by
  rintro x h
  obtain ⟨p,hp,hx⟩ := Set.mem_iUnion₂.mp h
  exact Set.mem_iUnion₂.mpr ⟨p,hp,Metric.ball_subset_closedBall hx⟩

theorem isOpen (U : BallFamily E) : IsOpen U.inner :=
  isOpen_biUnion (fun _ _ => Metric.isOpen_ball)

theorem compact [NormedSpace ℝ E] [FiniteDimensional ℝ E] (U : BallFamily E) : IsCompact U.outer :=
  U.balls.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)

/-- A simultaneous inner and outer cover with compact closure in the given open set. -/
theorem refine {K : C(N,E)} {V : Set E} (hv : IsOpen V) (hk : range K ⊆ V) :
    ∃ U : BallFamily E, range K ⊆ U.inner ∧ U.outer ⊆ V := by
  classical
  have h (x : N) : ∃ r > 0, Metric.closedBall (K x) r ⊆ V :=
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


structure AngularAxis (E : Type) [NormedAddCommGroup E] where
  s : BallFamily E
  angle : E → Angle
  continuous : ∀ x ∈ s.outer, ContinuousAt angle x

namespace AngularAxis

variable {N E : Type} [TopologicalSpace N] [CompactSpace N] [NormedAddCommGroup E]

open WildKnot.AngularAxis (direction dir_cont halfTurn zero_ne_half representative
  representative_cont representative_coe)

def domain (q : AngularAxis E) := q.s.inner
theorem isOpen (q : AngularAxis E) : IsOpen q.domain := q.s.isOpen
theorem continuousAt (q : AngularAxis E) {x} (h : x ∈ q.domain) :
    ContinuousAt q.angle x := q.continuous x (q.s.inside h)

/-- An angular coordinate on a neighborhood lifting the prescribed class on the embedding. -/
def valid (u : C(N,Angle)) (K : C(N,E)) (q : AngularAxis E) : Prop :=
  range K ⊆ q.domain ∧ ∃ f : C(N,ℝ),
    ∀ x, q.angle (K x) = u x + (f x : Angle)

theorem exists_exact (u : C(N,Angle)) (K : C(N,E)) (hK : IsEmbedding K) :
    ∃ q : AngularAxis E, range K ⊆ q.domain ∧ ∀ x, q.angle (K x) = u x := by
  let : TietzeExtension ℂ := .of_homeo Complex.equivRealProdCLM.toHomeomorph
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension' (K.continuous.isClosedEmbedding hK.injective)
    (⟨fun x => (Placement.param.symm (u x)).val,
      continuous_subtypeVal.comp (Placement.param.symm.continuous.comp u.continuous)⟩ : C(N,ℂ))
  have eq (x : N) : F (K x) = (Placement.param.symm (u x)).val := congrFun hF x
  have hs : range K ⊆ {p | F p ≠ 0} := by
    rintro _ ⟨x,rfl⟩
    change F (K x) ≠ 0
    rw [eq]
    exact Circle.coe_ne_zero _
  obtain ⟨s,hk,hv⟩ := BallFamily.refine (isOpen_ne_fun F.continuous continuous_const) hs
  refine ⟨⟨s,fun y => Placement.param (direction (F y)), fun y hy =>
    Placement.param.continuous.continuousAt.comp
      ((dir_cont (show F y ≠ 0 from hv hy)).comp F.continuous.continuousAt)⟩, hk, fun x => ?_⟩
  change Placement.param (direction (F (K x))) = u x
  simp [eq]

theorem exists_valid (u : C(N,Angle)) (K : C(N,E)) (hK : IsEmbedding K) : ∃ q, valid u K q := by
  obtain ⟨q,hs,he⟩ := exists_exact u K hK
  exact ⟨q,hs,0,by simp [he]⟩


/-- The validity of a fixed axis is open in the compact-open topology. -/
theorem stable {u : C(N,Angle)} {K : C(N,E)} {q : AngularAxis E} (hv : valid u K q) :
    ∀ᶠ L in 𝓝 K, valid u L q := by
  obtain ⟨hs,f,hf⟩ := hv
  let T (L : C(N,E)) (x : N) := q.angle (L x) - q.angle (K x)
  have h : ∀ᶠ L in 𝓝 K, ∀ x ∈ (Set.univ : Set N), L x ∈ q.domain ∧ T L x ≠ halfTurn := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have he : ContinuousAt (fun p : C(N,E) × N => p.1 p.2) (K,x) :=
      continuous_eval.continuousAt
    have hk : ContinuousAt (fun p : C(N,E) × N => K p.2) (K,x) :=
      (K.continuous.comp continuous_snd).continuousAt
    have hc := q.continuousAt (hs (mem_range_self x))
    have hd : ContinuousAt (fun p : C(N,E) × N => T p.1 p.2) (K,x) :=
      (hc.comp_of_eq he rfl).sub (hc.comp_of_eq hk rfl)
    exact (he.tendsto.eventually (q.isOpen.eventually_mem (hs (mem_range_self x)))).and
      (hd.eventually_ne (by simpa [T] using zero_ne_half))
  filter_upwards [h] with L hL
  have hm (x : N) := (hL x (mem_univ _)).1
  have hc : Continuous (fun x => representative (T L x)) := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (representative_cont (hL x (mem_univ _)).2).comp
      (((q.continuousAt (hm x)).comp L.continuous.continuousAt).sub
        ((q.continuousAt (hs (mem_range_self x))).comp K.continuous.continuousAt))
  refine ⟨range_subset_iff.mpr hm, f + ⟨_,hc⟩,fun x => ?_⟩
  change q.angle (L x) = u x + ((f x + representative (T L x) : ℝ) : Angle)
  rw [AddCircle.coe_add, representative_coe, ← add_assoc, ← hf]
  exact (add_sub_cancel _ _).symm

theorem cover (u : C(N,Angle)) (K : C(N,E)) (hK : IsEmbedding K) :
    ∃ q, ∀ᶠ L in 𝓝 K, valid u L q := by
  obtain ⟨q,hq⟩ := exists_valid u K hK
  exact ⟨q,stable hq⟩

/-- One uniformly bounded gauge on a compact neighborhood, independent of
the exponent subsequently used in the completed coefficient system. -/
theorem common [NormedSpace ℝ E] [FiniteDimensional ℝ E] {u : C(N,Angle)} {K : C(N,E)} (he : IsEmbedding K) {q p : AngularAxis E}
    (hq : valid u K q) (hp : valid u K p) :
    ∃ (s : BallFamily E) (g : C(s.outer,ℝ)) (B : ℝ),
      range K ⊆ s.inner ∧ s.outer ⊆ q.domain ∩ p.domain ∧
      ∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle) := by
  obtain ⟨sq,fq,eq⟩ := hq
  obtain ⟨sp,fp,ep⟩ := hp
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension' (K.continuous.isClosedEmbedding he.injective)
    (fq - fp)
  let d (x : E) := q.angle x - p.angle x - (F x : Angle)
  have hd (x) (h : x ∈ q.domain ∩ p.domain) : ContinuousAt d x :=
    ((q.continuousAt h.1).sub (p.continuousAt h.2)).sub
      (((AddCircle.continuous_mk' _).comp F.continuous).continuousAt)
  have hz (x : N) : d (K x) = 0 := by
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

end AngularAxis

variable {N E : Type} [TopologicalSpace N] [CompactSpace N] [NormedAddCommGroup E]

def domain (K : C(N,E)) (q : AngularAxis E) := q.domain \ range K

def axis (K : C(N,E)) (q : AngularAxis E) : C(↥(domain K q),Angle) :=
  ⟨fun x => q.angle x.val, continuous_iff_continuousAt.mpr
    fun x => (q.continuousAt x.property.1).comp continuousAt_subtypeVal⟩

def meridian (K : C(N,E)) (m : C(↥((range K)ᶜ),Angle)) (q : AngularAxis E) :
    C(↥(domain K q),Angle) :=
  m.comp ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtypeVal.subtype_mk _⟩

def phases (K : C(N,E)) (m : C(↥((range K)ᶜ),Angle)) (q : AngularAxis E) :=
  (axis K q).prodMk (meridian K m q)

def system (K : C(N,E)) (m : C(↥((range K)ᶜ),Angle)) (q : AngularAxis E) (r : ℕ) :=
  (Energy.cells (phases K m q) r).all.complex

def counts (K : C(N,E)) (m : C(↥((range K)ᶜ),Angle)) (q : AngularAxis E) (n : ℕ) :=
  Module.finrank Coeff (system K m q (n+1)).H₁

end
end WildKnot.Charts
