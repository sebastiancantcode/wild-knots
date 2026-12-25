module

public import WildKnot.CutHeight
public import WildKnot.Standard
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Compactifying a positive component

A proper homotopy induces a homotopy of one-point compactifications relative
to infinity. We apply this to the height of the terminal ray. Its inclusion
in a closed inner cylinder is a proper homotopy equivalence, including when
the curve fails to be locally flat.
-/

open Topology Filter Set unitInterval OnePoint

namespace WildKnot.Cut
noncomputable section

namespace Compactify
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The based extension of a proper map. -/
def lift (f : X → Y) (hf : IsProperMap f) : C(OnePoint X, OnePoint Y) := by
  refine ⟨OnePoint.map f, OnePoint.continuous_map hf.continuous ?_⟩
  refine (hasBasis_coclosedCompact.tendsto_iff hasBasis_coclosedCompact).2 ?_
  intro K hK
  exact ⟨f ⁻¹' K, ⟨hK.1.preimage hf.continuous, hf.isCompact_preimage hK.2⟩,
    fun _ h => h⟩

@[simp] theorem lift_infty (f : X → Y) (hf : IsProperMap f) : lift f hf ∞ = ∞ := rfl
@[simp] theorem lift_coe (f : X → Y) (hf : IsProperMap f) (x : X) :
    lift f hf ↑x = ↑(f x) := rfl

theorem lift_emb [T2Space Y] [LocallyCompactSpace Y] {f : X → Y} (hf : IsProperMap f)
    (hi : Function.Injective f) : IsClosedEmbedding (lift f hf) :=
  (lift f hf).continuous.isClosedEmbedding (Option.map_injective hi)

/-- Properness controls escape to infinity uniformly during the homotopy. -/
theorem continuous_family [T2Space X] (F : I × X → Y) (h : IsProperMap F) :
    Continuous fun p : I × OnePoint X => OnePoint.map (fun x => F (p.1,x)) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t,u⟩
  induction u using OnePoint.rec with
  | coe x =>
    apply ((IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).continuousAt_iff
      (x := (t,x))).mp
    exact (OnePoint.continuous_coe.comp h.continuous).continuousAt
  | infty =>
    change Tendsto _ (𝓝 (t,(∞ : OnePoint X))) (𝓝 (∞ : OnePoint Y))
    refine OnePoint.hasBasis_nhds_infty.tendsto_right_iff.mpr ?_
    rintro K ⟨_,hK⟩
    let D := Prod.snd '' (F ⁻¹' K)
    have hD : IsCompact D := (h.isCompact_preimage hK).image continuous_snd
    have hn : OnePoint.some '' Dᶜ ∪ {∞} ∈ 𝓝 (∞ : OnePoint X) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hD.isClosed,hD⟩
    filter_upwards [continuous_snd.continuousAt (x := (t,(∞ : OnePoint X))) hn]
      with ⟨s,v⟩ hv
    change v ∈ OnePoint.some '' Dᶜ ∪ {∞} at hv
    rcases hv with ⟨x,hx,rfl⟩ | rfl
    · exact Or.inl ⟨F (s,x),fun he => hx ⟨(s,x),he,rfl⟩,rfl⟩
    · exact Or.inr rfl

/-- Extend both endpoint maps and every intermediate map, fixing infinity. -/
def homotopy [T2Space X] {f g : C(X,Y)} (F : f.Homotopy g)
    (hf : IsProperMap f) (hg : IsProperMap g) (hF : IsProperMap F) :
    (lift f hf).HomotopyRel (lift g hg) {∞} where
  toFun p := OnePoint.map (fun x => F (p.1,x)) p.2
  continuous_toFun := continuous_family F hF
  map_zero_left u := by
    induction u using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (F.map_zero_left x)
  map_one_left u := by
    induction u using OnePoint.rec with
    | infty => rfl
    | coe x => exact congrArg OnePoint.some (F.map_one_left x)
  prop' _ := by rintro _ rfl; rfl

/-- A proper homotopy inverse remains an inverse relative to infinity. -/
def inverse [T2Space X] {f : C(X,Y)} {g : C(Y,X)} (hf : IsProperMap f) (hg : IsProperMap g)
    (H : (g.comp f).Homotopy (ContinuousMap.id X)) (hH : IsProperMap H) :
    ((lift g hg).comp (lift f hf)).HomotopyRel (ContinuousMap.id _) {∞} := by
  have h₀ : (lift g hg).comp (lift f hf) = lift (g.comp f) (hg.comp hf) := by
    ext x
    exact congrFun (OnePoint.map_comp g f).symm x
  have h₁ : ContinuousMap.id (OnePoint X) = lift (ContinuousMap.id X) isProperMap_id := by
    ext x
    exact congrFun OnePoint.map_id.symm x
  rw [h₀,h₁]
  exact homotopy H _ _ hH

end Compactify

namespace Line
open Standard

/-- The two ends of an open ray meet at the point at infinity. -/
def compactRay (a : ℝ) : OnePoint ↥(Ioi a) ≃ₜ Circle := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have he : Module.finrank ℝ ℝ = Module.finrank ℝ ↥(ℝ ∙ (1 : ℂ))ᗮ :=
    (Module.finrank_self _).trans
      (Submodule.finrank_orthogonal_span_singleton (one_ne_zero : (1 : ℂ) ≠ 0)).symm
  let e := (FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq he).some
  exact ((ray a).symm.trans e.toHomeomorph).onePointCongr.trans
    (onePointHyperplaneHomeoUnitSphere (norm_one : ‖(1 : ℂ)‖ = 1))

/-- The open unit cylinder above height b. -/
abbrev Ambient (b : ℝ) := ↥(Ioi b) × ↥(Metric.ball (0 : ℂ) 1)

/-- The solid cylinder of radius r above height b, including its side wall. -/
abbrev Inner (b r : ℝ) := ↥(Ioi b) × ↥(Metric.closedBall (0 : ℂ) r)

/-- Compactifying the open upper cylinder gives a 3-sphere. -/
def compactAmbient (b : ℝ) : OnePoint (Ambient b) ≃ₜ
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ((ray b).prodCongr Homeomorph.unitBall).symm.onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by
      rw [Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex,Fintype.card_fin]))

variable {η : ℝ} (L : Line Disk η) (b : ℝ) {r : ℝ}

/-- Uniform containment of the terminal component in the inner cylinder. -/
def Within (r : ℝ) := ∀ u : ↥(Ioi (L.last b)), ‖(L.curve u).2.val‖ ≤ r

variable (h : L.Within b r)

def core (h : L.Within b r) : C(↥(Ioi (L.last b)), Inner b r) where
  toFun u := (L.projection b u,⟨(L.curve u).2.val,by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact h u⟩)
  continuous_toFun := by fun_prop

def back (r : ℝ) : C(Inner b r, ↥(Ioi (L.last b))) where
  toFun p := (translate (L.last b) b).symm p.1
  continuous_toFun := (translate _ _).symm.continuous.comp continuous_fst

theorem back_proper (r : ℝ) : IsProperMap (L.back b r) :=
  (translate (L.last b) b).symm.isProperMap.comp isProperMap_fst_of_compactSpace

theorem projection_proper : IsProperMap (L.projection b) := by
  have h₀ : IsProperMap (fun u : ↥(Ioi (L.last b)) => ((0 : I),u)) :=
    isProperMap_of_comp_of_t2 (continuous_const.prodMk continuous_id)
      continuous_snd isProperMap_id
  have he : (L.deformation b) ∘ (fun u => ((0 : I),u)) = L.projection b :=
    funext (L.deformation b).apply_zero
  rw [← he]
  exact (L.proper_deformation b).comp h₀

theorem core_proper : IsProperMap (L.core b h) :=
  isProperMap_of_comp_of_t2 (L.core b h).continuous continuous_fst (L.projection_proper b)

theorem core_injective : Function.Injective (L.core b h) := by
  intro x y he
  apply Subtype.ext
  apply L.injective
  exact Prod.ext (congrArg (fun p => p.1.val) he)
    (Subtype.ext (congrArg (fun p => p.2.val) he))

/-- On the parameter ray the comparison is the proper height deformation,
followed by translation back to the ray. -/
def leftHomotopy (h : L.Within b r) :
    ((L.back b r).comp (L.core b h)).Homotopy (ContinuousMap.id _) where
  toFun p := (translate (L.last b) b).symm (L.deformation b p)
  continuous_toFun := (translate _ _).symm.continuous.comp (L.deformation b).continuous
  map_zero_left u := by rw [(L.deformation b).apply_zero]; rfl
  map_one_left u := by
    rw [(L.deformation b).apply_one]
    exact (translate _ _).symm_apply_apply u

theorem left_proper : IsProperMap (L.leftHomotopy b h) :=
  (translate _ _).symm.isProperMap.comp (L.proper_deformation b)

/-- Straight paths stay in the closed transverse disk. -/
def blend (r : ℝ) (t : I) (x y : ↥(Metric.closedBall (0 : ℂ) r)) :
    ↥(Metric.closedBall (0 : ℂ) r) :=
  ⟨(1 - t.val) • x.val + t.val • y.val,
    convex_closedBall _ _ x.property y.property (sub_nonneg.mpr t.property.2) t.property.1
      (sub_add_cancel _ _)⟩

@[simp] theorem blend_zero (x y : ↥(Metric.closedBall (0 : ℂ) r)) :
    blend r 0 x y = x := by apply Subtype.ext; simp [blend]
@[simp] theorem blend_one (x y : ↥(Metric.closedBall (0 : ℂ) r)) :
    blend r 1 x y = y := by apply Subtype.ext; simp [blend]

/-- On the cylinder use the same height deformation together with the
straight transverse homotopy from the curve to the given point. -/
def rightHomotopy (h : L.Within b r) :
    ((L.core b h).comp (L.back b r)).Homotopy (ContinuousMap.id _) where
  toFun p := (L.deformation b (p.1,L.back b r p.2),
    blend r p.1 (L.core b h (L.back b r p.2)).2 p.2.2)
  continuous_toFun := by
    apply Continuous.prodMk
    · exact (L.deformation b).continuous.comp
        (continuous_fst.prodMk ((L.back b r).continuous.comp continuous_snd))
    · unfold blend
      fun_prop
  map_zero_left p := by
    rw [(L.deformation b).apply_zero,blend_zero]
    rfl
  map_one_left p := by
    rw [(L.deformation b).apply_one,blend_one]
    exact Prod.ext ((translate _ _).apply_symm_apply p.1) rfl

theorem right_proper : IsProperMap (L.rightHomotopy b h) :=
  isProperMap_of_comp_of_t2 (L.rightHomotopy b h).continuous continuous_fst
    ((L.proper_deformation b).comp (isProperMap_id.prodMap (L.back_proper b r)))

def compactCore (h : L.Within b r) :
    C(OnePoint ↥(Ioi (L.last b)), OnePoint (Inner b r)) :=
  Compactify.lift (L.core b h) (L.core_proper b h)

def compactBack (r : ℝ) :
    C(OnePoint (Inner b r), OnePoint ↥(Ioi (L.last b))) :=
  Compactify.lift (L.back b r) (L.back_proper b r)

theorem compactCore_emb : IsClosedEmbedding (L.compactCore b h) := by
  have : LocallyCompactSpace ↥(Ioi b) := isOpen_Ioi.locallyCompactSpace
  exact Compactify.lift_emb (L.core_proper b h) (L.core_injective b h)

def compactLeft (h : L.Within b r) :
    ((L.compactBack b r).comp (L.compactCore b h)).HomotopyRel (ContinuousMap.id _) {∞} :=
  Compactify.inverse (L.core_proper b h) (L.back_proper b r)
    (L.leftHomotopy b h) (L.left_proper b h)

def compactRight (h : L.Within b r) :
    ((L.compactCore b h).comp (L.compactBack b r)).HomotopyRel (ContinuousMap.id _) {∞} :=
  Compactify.inverse (L.back_proper b r) (L.core_proper b h)
    (L.rightHomotopy b h) (L.right_proper b h)

/-- The compactified terminal inclusion is a homotopy equivalence. Its
inverse and both homotopies preserve the point at infinity. -/
def compactEquiv (h : L.Within b r) :
    ContinuousMap.HomotopyEquiv (OnePoint ↥(Ioi (L.last b))) (OnePoint (Inner b r)) where
  toFun := L.compactCore b h
  invFun := L.compactBack b r
  left_inv := ⟨(L.compactLeft b h).toHomotopy⟩
  right_inv := ⟨(L.compactRight b h).toHomotopy⟩

@[simp] theorem compactCore_infty : L.compactCore b h ∞ = ∞ := rfl
@[simp] theorem compactBack_infty (r : ℝ) : L.compactBack b r ∞ = ∞ := rfl
@[simp] theorem compactCore_coe (u : ↥(Ioi (L.last b))) :
    L.compactCore b h ↑u = ↑(L.core b h u) := rfl
@[simp] theorem compactBack_coe (r : ℝ) (p : Inner b r) :
    L.compactBack b r ↑p = ↑(L.back b r p) := rfl

def wallInclusion (hr : r < 1) :
    ↥(Metric.closedBall (0 : ℂ) r) → ↥(Metric.ball (0 : ℂ) 1) :=
  Set.inclusion (Metric.closedBall_subset_ball hr)

def inAmbient (hr : r < 1) : Inner b r → Ambient b := Prod.map id (wallInclusion hr)

theorem ambient_proper (hr : r < 1) : IsProperMap (inAmbient b hr) :=
  isProperMap_id.prodMap (continuous_inclusion (Metric.closedBall_subset_ball hr)).isProperMap

/-- The compactification of the smaller closed cylinder is a closed subset
of the compactification of the open unit cylinder. -/
def compactInclusion (hr : r < 1) :
    C(OnePoint (Inner b r), OnePoint (Ambient b)) :=
  Compactify.lift (inAmbient b hr) (ambient_proper b hr)

theorem compactInclusion_emb (hr : r < 1) : IsClosedEmbedding (compactInclusion b hr) := by
  have : LocallyCompactSpace ↥(Ioi b) := isOpen_Ioi.locallyCompactSpace
  have : LocallyCompactSpace ↥(Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball.locallyCompactSpace
  apply Compactify.lift_emb
  intro p q hp
  exact Prod.ext (congrArg (Prod.fst : Ambient b → ↥(Ioi b)) hp) (Subtype.ext (congrArg (fun z => z.2.val) hp))

/-- The compactified positive component as a parametrized circle. -/
def compactCircle (h : L.Within b r) (hr : r < 1) : Circle → OnePoint (Ambient b) :=
  compactInclusion b hr ∘ L.compactCore b h ∘ (compactRay (L.last b)).symm

theorem compactCircle_emb (hr : r < 1) : IsClosedEmbedding (L.compactCircle b h hr) :=
  (compactInclusion_emb b hr).comp
    ((L.compactCore_emb b h).comp (compactRay _).symm.isClosedEmbedding)

@[simp] theorem compactCircle_infty (hr : r < 1) :
    L.compactCircle b h hr (compactRay (L.last b) ∞) = ∞ := by
  rw [compactCircle,Function.comp_apply,Function.comp_apply,Homeomorph.symm_apply_apply]
  rfl

theorem compactCircle_coe (hr : r < 1) (u : ↥(Ioi (L.last b))) :
    L.compactCircle b h hr (compactRay (L.last b) ↑u) = ↑(inAmbient b hr (L.core b h u)) := by
  rw [compactCircle,Function.comp_apply,Function.comp_apply,Homeomorph.symm_apply_apply]
  rfl

/-! ## Enlarging the ambient disk to the full plane -/

/-- In this version the ambient open cylinder has no transverse radius bound. -/
abbrev Exterior (b : ℝ) := ↥(Ioi b) × ℂ

def place (b : ℝ) (z : Exterior b) : ℝ × ℂ := (z.1.val,z.2)

def inExterior (b r : ℝ) : Inner b r → Exterior b := Prod.map id Subtype.val

theorem exterior_proper (b r : ℝ) : IsProperMap (inExterior b r) :=
  isProperMap_id.prodMap Metric.isClosed_closedBall.isProperMap_subtypeVal

def compactExteriorInclusion (b r : ℝ) :
    C(OnePoint (Inner b r), OnePoint (Exterior b)) :=
  Compactify.lift (inExterior b r) (exterior_proper b r)

theorem compactExteriorInclusion_emb (b r : ℝ) :
    IsClosedEmbedding (compactExteriorInclusion b r) := by
  have : LocallyCompactSpace ↥(Ioi b) := isOpen_Ioi.locallyCompactSpace
  apply Compactify.lift_emb
  intro p q hp
  exact Prod.ext (congrArg (Prod.fst : Exterior b → ↥(Ioi b)) hp)
    (Subtype.ext (congrArg (Prod.snd : Exterior b → ℂ) hp))

@[simp] theorem compactExteriorInclusion_infty (b r : ℝ) :
    compactExteriorInclusion b r ∞ = ∞ := rfl

@[simp] theorem compactExteriorInclusion_coe (b r : ℝ) (x : Inner b r) :
    compactExteriorInclusion b r ↑x = ↑(inExterior b r x) := rfl

def compactExterior (b : ℝ) : OnePoint (Exterior b) ≃ₜ
    ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ((ray b).prodCongr (Homeomorph.refl ℂ)).symm.onePointCongr.trans
    (onePointEquivSphereOfFinrankEq (by
      rw [Module.finrank_prod,Module.finrank_self,Complex.finrank_real_complex,Fintype.card_fin]))

theorem compactInner_t2 (b r : ℝ) : T2Space (OnePoint (Inner b r)) := by
  have : LocallyCompactSpace ↥(Ioi b) := isOpen_Ioi.locallyCompactSpace
  infer_instance

theorem compactRay_t2 (a : ℝ) : T2Space (OnePoint ↥(Ioi a)) := by
  have : LocallyCompactSpace ↥(Ioi a) := isOpen_Ioi.locallyCompactSpace
  infer_instance

end Line
end
end WildKnot.Cut
