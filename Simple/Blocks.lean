module

public import WildKnot.EnergySeams
public import WildKnot.FramingCompression

@[expose] public section
/-!
# Injection for every clasp branch

Carry the geometric decomposition of the actual block, its meridional
calibration, and the completed excision argument along an arbitrary
candidate. A local instance selects the branch throughout the calculation.
The stage-independent theorems used in the specialization are reused.
-/

namespace WildKnot.Clasp.Parametric
noncomputable section
open TubeLift TubeLift.Collar Topology Set PathBar

class Selection where
  candidate : Candidate Wall.framing

-- The local instance fixes a single branch for every cut in the calculation.
set_option linter.concreteInstances false
variable [selection : Selection]

abbrev selectedBranch := selection.candidate
abbrev knot : Curves := selectedBranch.knot

-- BlockGeometry
section

def degree (i : ℕ) := (selectedBranch.stages (i+1)).degree

theorem degree_pos (i : ℕ) : 0 < degree i :=
  lt_of_le_of_lt (Nat.zero_le _) (selectedBranch.branch.degrees (Nat.lt_succ_self i))

instance degree_ne (i : ℕ) : NeZero (degree i) := ⟨(degree_pos i).ne'⟩

def run (i : ℕ) : Run (selectedBranch.stages i) (selectedBranch.stages (i+1)) (degree i) (i+1) :=
  Classical.choice (run_exists (selectedBranch.branch.step i))

/-- The actual complement used for the block cuts. -/
def complement : Set (ℂ × ℝ) := AngularAxis.standard.domain \ range knot

theorem in_core_all (i : ℕ) : range knot ⊆ closedCore (selectedBranch.stages i) := by
  have h : range knot ⊆ range (selectedBranch.stages (i+1)).chart := by
    rw [knot,selectedBranch.branch.image]
    exact iInter_subset _ (i+1)
  have he := (run i).nested (Fin.le_last (0 : Fin (i+1)).succ)
  have hh := (run i).tucked 0
  dsimp only at he
  rw [(run i).last] at he
  rw [Fin.castSucc_zero,(run i).first] at hh
  exact (h.trans he).trans hh

variable (i : ℕ)
abbrev stage := (run i).atStage

theorem stage_core (j : Fin (i+2)) : range knot ⊆ closedCore (stage i j) := by
  have h := (run i).core_nested (Fin.le_last j)
  dsimp only at h
  rw [(run i).last] at h
  exact (in_core_all (i+1)).trans h

theorem stage_inside (j : Fin (i+2)) : range (stage i j).chart ⊆ AngularAxis.standard.domain := by
  have h := (run i).nested (Fin.zero_le j)
  dsimp only at h
  rw [(run i).first] at h
  have h' : range (selectedBranch.stages i).chart ⊆ range (selectedBranch.stages 0).chart :=
    selectedBranch.branch.nested (Nat.zero_le _)
  rw [show selectedBranch.stages 0 = start from selectedBranch.branch.start] at h'
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy⟩ := h' (h (mem_range_self x))
  rw [← hy]
  exact (AngularAxis.standard_chart y).1

def insideCut (j : Fin (i+2)) := interior (range (stage i j).chart) \ range knot
def outsideCut := AngularAxis.standard.domain \ closedCore (stage i 0)
def region (j : Fin (i+1)) := openLayer (stage i j.castSucc) (stage i j.succ)

theorem outer_cover : outsideCut i ∪ insideCut i 0 = complement := by
  ext x
  have h₁ := stage_core i 0
  have h₂ := core_inside (stage i 0)
  have h₃ := stage_inside i 0
  unfold outsideCut insideCut complement
  grind [interior_subset]

theorem outer_overlap : outsideCut i ∩ insideCut i 0 = band (stage i 0) := by
  ext x
  have h₁ := stage_core i 0
  have h₂ := stage_inside i 0
  unfold outsideCut insideCut band
  grind [interior_subset]

theorem region_inside (j : Fin (i+1)) : region i j ⊆ complement := by
  intro x hx
  exact ⟨stage_inside i _ (interior_subset hx.1),fun hk => hx.2 (stage_core i _ hk)⟩

theorem region_cover (j : Fin (i+1)) :
    region i j ∪ insideCut i j.succ = insideCut i j.castSucc := by
  unfold insideCut
  have eq := ((run i).tucked j).cover
  rw [← eq]
  rw [Set.union_sdiff_distrib]
  have eq' : region i j \ range knot = region i j := by
    ext x
    exact ⟨fun h => h.1,fun h => ⟨h,(region_inside i j h).2⟩⟩
  exact congrArg (fun S => S ∪ (interior (range (stage i j.succ).chart) \ range knot)) eq'.symm

theorem region_overlap (j : Fin (i+1)) :
    region i j ∩ insideCut i j.succ = band (stage i j.succ) := by
  rw [← ((run i).tucked j).overlap]
  ext x
  constructor
  · exact fun h => ⟨h.1,h.2.1⟩
  · exact fun h => ⟨h.1,h.2,(region_inside i j h.1).2⟩
end

-- BlockComparison
section

variable (i : ℕ)

/-- The open region within the actual complement, mapped to the lifted
pattern model by removing the two collars and undoing the change of scale. -/
def regionEquiv (j : Fin (i+1)) :
    ContinuousMap.HomotopyEquiv (region i j) (Cyclic.Upstairs (degree i)) :=
  (openEquiv ((run i).tucked j)).trans ((run i).identify j)

abbrev regionSystem (j : Fin (i+1)) (sign : Bool) :=
  Total.complex ((Cyclic.projection (degree i)).comp (regionEquiv i j).toFun)
    Wall.epi.routes (Wall.epi.localSystem (degree i) sign).χ

def regionInto (j : Fin (i+1)) (sign : Bool) :
    MV.Into (Wall.epi.total (degree i) sign) (regionSystem i j sign) :=
  Total.into _ _ _ (regionEquiv i j)

theorem region_nonzero (j : Fin (i+1)) (sign : Bool) :
    Nontrivial (regionSystem i j sign).H₁ :=
  (regionInto i j sign).nonzero (finite_lift _ _)
end

-- PathBarOverlap
section

variable (i : ℕ)

abbrev regionProjection (j : Fin (i+1)) :=
  (Cyclic.projection (degree i)).comp (regionEquiv i j).toFun

abbrev bandProjection (j : Fin (i+2)) :=
  (Wall.insideMap (degree i)).comp (orient (stage i j))

abbrev bandChains (j : Fin (i+2)) (sign : Bool) :=
  Total.complex (bandProjection i j) Wall.epi.routes (Wall.epi.localSystem (degree i) sign).χ

theorem band_projection_mid (j : Fin (i+2)) :
    (bandProjection i j).comp (sectionMid (stage i j)) = Wall.insideMap (degree i) := by
  apply ContinuousMap.ext
  intro x
  rw [bandProjection,ContinuousMap.comp_apply,ContinuousMap.comp_apply,orient_mid]

def bandInto (j : Fin (i+2)) (sign : Bool) :
    MV.Into (bandChains i j sign) (Wall.boundarySystem (degree i) sign).singular := by
  let T := Wall.boundarySystem (degree i) sign
  refine (Total.into_of_agree (bandEquiv (stage i j)).symm
    (p := bandProjection i j) (R := Wall.epi.routes)
    (χ := (Wall.epi.localSystem (degree i) sign).χ)
    (l := ContinuousMap.id Framing.Boundary) (S := T.routes) (ψ := T.transport.χ) ?_).trans
    T.intoSingular
  change Total.Agree ((bandProjection i j).comp (sectionMid (stage i j))) _ _ _ _ _
  rw [band_projection_mid]
  exact Wall.agree _ _

theorem band_vanish (j : Fin (i+2)) (sign : Bool) : Subsingleton (bandChains i j sign).H₁ :=
  (bandInto i j sign).trivial (Wall.boundarySystem (degree i) sign).vanish

abbrev parentMap (j : Fin (i+1)) : C(↥(band (stage i j.castSucc)),↥(region i j)) := Cyclic.fromParent ((run i).tucked j)

abbrev childMap (j : Fin (i+1)) : C(↥(band (stage i j.succ)),↥(region i j)) := Cyclic.fromChild ((run i).tucked j)

abbrev SameCoefficient {Y : Type} [TopologicalSpace Y] (sign : Bool) (f g : C(Y,Complement)) :=
  Total.Agree f Wall.epi.routes (Wall.epi.localSystem (degree i) sign).χ
    g Wall.epi.routes (Wall.epi.localSystem (degree i) sign).χ

theorem child_agrees (j : Fin (i+1)) (sign : Bool) :
    SameCoefficient i sign ((regionProjection i j).comp (childMap i j))
      (bandProjection i j.succ) := by
  rw [regionProjection,bandProjection,Wall.insideMap,ContinuousMap.comp_assoc,ContinuousMap.comp_assoc]
  exact Total.agree_of_homotopy (Cyclic.projection (degree i)) Wall.epi.routes
    (Wall.epi.localSystem (degree i) sign).χ
    (Cyclic.childHom (degree i) ((run i).innerScale j) ((run i).outerScale j) ((run i).insertion j))

theorem parent_agrees (j : Fin (i+1)) (sign : Bool) :
    SameCoefficient i sign ((regionProjection i j).comp (parentMap i j))
      (bandProjection i j.castSucc) :=
  (Total.agree_of_homotopy (Cyclic.projection (degree i)) Wall.epi.routes
    (Wall.epi.localSystem (degree i) sign).χ
    (Cyclic.parentHom (degree i) (Wall.framing (degree i)) ((run i).innerScale j) ((run i).outerScale j) ((run i).insertion j))).trans
    ((Wall.Outer.matching (degree i) 1 (by norm_num) sign).precomp
      (orient (stage i j.castSucc)))

theorem band_inside (j : Fin (i+2)) : band (stage i j) ⊆ complement :=
  fun _ h => ⟨stage_inside i j (interior_subset h.1),fun h' => h.2 (stage_core i j h')⟩

abbrev bandInclusion (j : Fin (i+2)) :=
  ContinuousMap.inclusion (band_inside i j)

abbrev regionInclusion (j : Fin (i+1)) :=
  ContinuousMap.inclusion (region_inside i j)

namespace Ambient
variable {X : Type} [TopologicalSpace X] {b : X} (p : C(↥complement,X))
    (R : Routes b) (χ : Loops b →* Coeff) (sign : Bool)

/-- Restriction of an ambient character to the actual open regions. -/
def Calibrated : Prop :=
  ∀ j, Total.Agree (p.comp (regionInclusion i j)) R χ (regionProjection i j) Wall.epi.routes
    (Wall.epi.localSystem (degree i) sign).χ

/-- The character on every band is forced by the region characters. -/
theorem on_band (h : Calibrated i p R χ sign) (j : Fin (i+2)) :
    Total.Agree (p.comp (bandInclusion i j)) R χ (bandProjection i j) Wall.epi.routes
      (Wall.epi.localSystem (degree i) sign).χ := by
  cases j using Fin.cases with
  | zero =>
    exact ((h 0).precomp (parentMap i 0)).trans (parent_agrees i 0 sign)
  | succ j =>
    exact ((h j).precomp (childMap i j)).trans (child_agrees i j sign)

abbrev onRegion (j : Fin (i+1)) := Total.complex (p.comp (regionInclusion i j)) R χ

abbrev onBand (j : Fin (i+2)) := Total.complex (p.comp (bandInclusion i j)) R χ
end Ambient
end

-- PathBarAmbient
section
open unitInterval
open Standard (winding loopClass)
theorem correct_branch (i : ℕ) : (selectedBranch.stages i).axisCorrect := by
  induction i with
  | zero =>
    rw [show selectedBranch.stages 0 = start from selectedBranch.branch.start]
    exact axisCorrect_start
  | succ i ih =>
    have h := (run i).correct ih (Fin.last _)
    rw [(run i).last] at h
    exact h

variable (i : ℕ)

theorem stage_correct (j : Fin (i+2)) : (stage i j).axisCorrect :=
  (run i).correct (correct_branch i) j

theorem stage_winds : ∀ j, Winds (stage i j) knot := by
  apply Fin.reverseInduction
  · rw [stage,(run i).last]
    exact limit_winds selectedBranch.branch (i+1)
  · exact fun j ih => ih.parent ((run i).next j)

theorem core_homotopy (j : Fin (i+2)) :
    (stage i j).core.HomotopicWith knot (fun L => range L ⊆ closedCore (stage i j)) :=
  (stage_winds i j).homotopic_core (stage_core i j)

namespace Ambient

def axis : C(↥complement,Angle) :=
  ⟨fun x => AngularAxis.standard.angle x.val, continuous_iff_continuousAt.mpr
    fun x => (AngularAxis.standard.continuousAt x.property.1).comp continuousAt_subtypeVal⟩

def berry : C(↥complement,Angle) :=
  Berry.phaseOn knot ⟨Subtype.val,continuous_subtypeVal⟩ (fun x => x.property.2)

def phases := axis.prodMk berry

variable (j : Fin (i+1))

def childPhase : C(↥(region i j),Angle) :=
  Berry.phaseOn (stage i j.succ).core ⟨Subtype.val,continuous_subtypeVal⟩ (by
    intro x
    rintro ⟨u,h⟩
    exact avoids_axis x ⟨Placement.param u,h⟩)

theorem berry_winding {x : region i j} (p : Path x x) :
    winding (berry.comp (regionInclusion i j)) (loopClass p) =
      winding (childPhase i j) (loopClass p) :=
  Berry.winding_move (h := fun x => show x.val ∉ range (stage i j.succ).core from
      fun ⟨u,h⟩ => avoids_axis x ⟨Placement.param u,h⟩)
    (u := (⟨Subtype.val,continuous_subtypeVal⟩ : C(↥(region i j),ℂ × ℝ)))
    (k := fun x => (region_inside i j x.property).2)
    (core_homotopy i j.succ) (fun x => x.property.2) (loopClass p)

/-- Read the parent solid-torus coordinates after pushing the inner
collar to the child boundary. -/
def parentCoordinates : C(↥(region i j),Solid) :=
  (read (stage i j.castSucc) (stage i j.succ)).comp (ontoClosed ((run i).tucked j))

theorem parent_angle (x : region i j) :
    (parentCoordinates i j x).1 =
      Cyclic.upperAngle (degree i) ((regionEquiv i j).toFun x) := rfl

def axisMotion : C(I × ↥(region i j),Angle) :=
  (axis.comp (regionInclusion i j)).comp (pushMotion ((run i).tucked j))

def pushedAxis : C(↥(region i j),Angle) :=
  ⟨fun x => axisMotion i j (1,x),
    (axisMotion i j).continuous.comp (continuous_const.prodMk continuous_id)⟩

def axisHomotopy : (axis.comp (regionInclusion i j)).Homotopy (pushedAxis i j) where
  toContinuousMap := axisMotion i j
  map_zero_left x := congrArg (axis.comp (regionInclusion i j)) (push_zero ((run i).tucked j) x)
  map_one_left _ := rfl

/-- The chart error on the entire region is a continuous real gauge. -/
theorem pushedAxis_correction :
    ∃ g : C(↥(region i j),ℝ), ∀ x, pushedAxis i j x =
      Cyclic.upperAngle (degree i) ((regionEquiv i j).toFun x) + (g x : Angle) := by
  obtain ⟨f,hf⟩ := stage_correct i j.castSucc
  refine ⟨f.comp (parentCoordinates i j),fun x => ?_⟩
  rw [← parent_angle,ContinuousMap.comp_apply,← hf]
  exact congrArg AngularAxis.standard.angle (chart_read (ontoClosed ((run i).tucked j) x)).symm

theorem axis_winding {x : region i j} (p : Path x x) :
    winding (axis.comp (regionInclusion i j)) (loopClass p) =
      winding (Cyclic.upperAngle (degree i))
        (loopClass (p.map (regionEquiv i j).toFun.continuous)) := by
  obtain ⟨g,hg⟩ := pushedAxis_correction i j
  rw [Standard.winding_homotopy (axisHomotopy i j),← Standard.winding_comp]
  exact Standard.winding_corrected g hg _

/-- The only remaining calibration is meridional, involving a finite-stage
core in place of the limit. The bit permits either orientation convention. -/
def Realizes (neg : Bool) : Prop :=
  ∀ (j : Fin (i+1)) (x : region i j) (p : Path x x),
    winding (childPhase i j) (loopClass p) =
      if neg then -Wall.epi.meridian (degree i) (p.map (regionEquiv i j).toFun.continuous)
      else Wall.epi.meridian (degree i) (p.map (regionEquiv i j).toFun.continuous)

abbrev coefficients (mer axial : Bool) :=
  angleCharacter (Standard.signed_ne mer) (Wall.signed_axis_ne (degree i) axial)

theorem calibrated_signed (mer axial : Bool) (hm : Realizes i (mer != axial)) :
    Calibrated i phases angleRoutes (coefficients i mer axial) (!axial) := by
  intro j x p
  change Total.transport ((axis.comp (regionInclusion i j)).prodMk
      (berry.comp (regionInclusion i j))) angleRoutes (coefficients i mer axial) p =
    Total.transport (Cyclic.projection (degree i)) Wall.epi.routes
      (Wall.epi.localSystem (degree i) (!axial)).χ (p.map (regionEquiv i j).toFun.continuous)
  rw [coefficients,angle_transport,Wall.epi.transport_loop,Bool.not_not,
    axis_winding,berry_winding,hm j x p]
  cases mer <;> cases axial <;> simp [signed,zpow_neg]

end Ambient
end

-- PathBarRealizes
section
open Layer
theorem branch_calibrated (h : start.calibrated) (i : ℕ) :
    (selectedBranch.stages i).calibrated := by
  induction i with
  | zero =>
    rw [show selectedBranch.stages 0 = start from selectedBranch.branch.start]
    exact h
  | succ i ih =>
    have hx := (run i).inherit_calibration ih (Fin.last _)
    rw [(run i).last] at hx
    exact hx

theorem Ambient.realizes_of_start (h : start.calibrated) (i : ℕ) : Ambient.Realizes i false := by
  intro j x p
  exact finite_formula (degree i) ((run i).innerScale j) ((run i).outerScale j)
    ((run i).insertion j) ((run i).inherit_calibration (branch_calibrated h i) j.castSucc) p
end

namespace Ambient

-- PathBarCalibration
section

theorem realizes (i : ℕ) : Realizes i false := realizes_of_start Berry.Round.calibrated i

theorem actual (i : ℕ) (rev : Bool) :
    Calibrated i phases angleRoutes (coefficients i rev rev) (!rev) :=
  calibrated_signed i rev rev (by simpa using realizes i)
end

-- BoundedTorusLayer
section
open Energy
variable (i : ℕ) (j : Fin (i+1))

def regionIntermediate :
    Intermediate (phases.comp (regionInclusion i j)) (intoOpen ((run i).tucked j)) :=
  intermediate _ _

def regionCompression : C(↥(region i j),↥(regionIntermediate i j).V) :=
  compress _ _

def regionHomotopy : (ContinuousMap.id ↥(region i j)).Homotopy
    ((ContinuousMap.inclusion (regionIntermediate i j).sub).comp (regionCompression i j)) :=
  homOpen ((run i).tucked j)
end

-- BoundedTorusClasp
section
open Energy
variable (i : ℕ) (j : Fin (i+2))

def axisInChart : C(Solid,Angle) :=
  ⟨fun x => AngularAxis.standard.angle ((stage i j).chart x),
    continuous_iff_continuousAt.mpr fun x =>
      (AngularAxis.standard.continuousAt (stage_inside i j (mem_range_self x))).comp
        (stage i j).chart.continuous.continuousAt⟩

def bandGoodCover : GoodCover (phases.comp (bandInclusion i j)) :=
  goodCover (stage i j) _ (axisInChart i j) fun x =>
    congrArg AngularAxis.standard.angle (chart_unpack (stage i j) (band_in _) x).symm
end

-- EnergyCuts
section
open Module Chains TauCeti
variable (i : ℕ)

abbrev piece (S : Set (ℂ × ℝ)) := Energy.part phases (degree i) (Subtype.val ⁻¹' S)

theorem holonomy : Calibrated i phases angleRoutes (Energy.character (degree i)) true :=
  actual i false

theorem ordinary_region (j : Fin (i+1)) :
    Nontrivial (onRegion i phases angleRoutes (Energy.character (degree i)) j).H₁ :=
  (holonomy i j).symm.into.nonzero (region_nonzero i j true)

theorem ordinary_band (j : Fin (i+2)) :
    Subsingleton (onBand i phases angleRoutes (Energy.character (degree i)) j).H₁ :=
  (on_band i _ _ _ _ (holonomy i) j).into.trivial (band_vanish i j true)

theorem narrow_band (j : Fin (i+2)) :
    Subsingleton ((bandGoodCover i j).narrow (degree i)).H₁ :=
  let := ordinary_band i j
  (bandGoodCover i j).singularEquiv (degree i) |>.injective.subsingleton

def BandRefinement : Prop := ∀ j : Fin (i+2), Nonempty
  ((Energy.cells (phases.comp (bandInclusion i j)) (degree i)).all.H₁ ≃ₗ[Coeff]
    ((bandGoodCover i j).narrow (degree i)).H₁)

def LayerInjection : Prop := ∀ j : Fin (i+1), Function.Injective
  (Energy.cells (phases.comp (regionInclusion i j)) (degree i)).all.includeFinite.induced

theorem on_band_zero (b : BandRefinement i) (j : Fin (i+2)) :
    Subsingleton (piece i (band (stage i j))).H₁ := by
  obtain ⟨e⟩ := b j
  let := narrow_band i j
  exact ((Energy.inclusionEquiv (degree i) phases (band_inside i j)).symm.trans e).injective.subsingleton

theorem on_region_nonzero (l : LayerInjection i) (j : Fin (i+1)) :
    Nontrivial (piece i (region i j)).H₁ := by
  let e := Energy.finiteEquiv (phases.comp (regionInclusion i j)) (degree i)
  let f := Energy.inclusionEquiv (degree i) phases (region_inside i j)
  let := ordinary_region i j
  exact (f.injective.comp ((l j).comp e.injective)).nontrivial

variable (ex : Energy.Binary phases (degree i)) (b : BandRefinement i)

include ex in
theorem split (U V W : Set (ℂ × ℝ)) (hu : IsOpen U) (hv : IsOpen V)
    (cov : U ∪ V = W) (zero : Subsingleton (piece i (U ∩ V)).H₁) :
    ∃ f : (piece i U).H₁ × (piece i V).H₁ →ₗ[Coeff] (piece i W).H₁,
      Function.Injective f := by
  subst W
  obtain ⟨e⟩ := ex _ _ (hu.preimage continuous_subtypeVal) (hv.preimage continuous_subtypeVal)
  have h : Subsingleton ((piece i U).inter (piece i V)).H₁ := by
    rw [piece,piece,Energy.inter]
    exact zero
  exact ⟨e.toLinearMap.comp ((piece i U).gluingMap (piece i V)),
    e.injective.comp (MV.injection _ _ h)⟩

theorem inside_open (j : Fin (i+2)) : IsOpen (insideCut i j) :=
  isOpen_interior.sdiff (isCompact_range knot.continuous).isClosed

include ex b

theorem step (l : LayerInjection i) (j : Fin (i+1)) :
    ∃ f : (Coeff × (piece i (insideCut i j.succ)).H₁) →ₗ[Coeff]
      (piece i (insideCut i j.castSucc)).H₁, Function.Injective f := by
  obtain ⟨g,hg⟩ := split i ex (region i j) _ _ (open_layer _ _) (inside_open i j.succ)
    (region_cover i j) (by rw [region_overlap]; exact on_band_zero i b _)
  obtain ⟨x,hx⟩ := @exists_ne _ (on_region_nonzero i l j) 0
  let φ : Coeff →ₗ[Coeff] (piece i (region i j)).H₁ := LinearMap.id.smulRight x
  refine ⟨g.comp (LinearMap.prodMap φ LinearMap.id),hg.comp ?_⟩
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (smul_left_injective Coeff hx h₁) h₂

theorem classes (l : LayerInjection i) :
    ∃ f : Vec (i+1) →ₗ[Coeff] (Energy.system knot AngularAxis.standard (degree i)).H₁,
      Function.Injective f := by
  obtain ⟨f,hf⟩ := MV.independent (fun j => (piece i (insideCut i j)).complex)
    (step i ex b l)
  have ho : IsOpen (outsideCut i) := AngularAxis.standard.isOpen.sdiff (closed_core _)
  obtain ⟨g,hg⟩ := split i ex _ _ _ ho (inside_open i 0) (outer_cover i)
    (by rw [outer_overlap]; exact on_band_zero i b _)
  have eq : piece i complement = (Energy.cells phases (degree i)).all := by
    unfold piece
    rw [show Subtype.val ⁻¹' complement = (univ : Set ↥complement) from
      eq_univ_of_forall fun x => x.property, Energy.all]
  change ∃ f : Vec (i+1) →ₗ[Coeff] (Energy.cells phases (degree i)).all.H₁, Function.Injective f
  rw [← eq]
  exact ⟨g.comp ((0 : Vec (i+1) →ₗ[Coeff] (piece i (outsideCut i)).H₁).prod f),
    hg.comp fun _ _ h => hf (congrArg Prod.snd h)⟩
end

-- FramingCompression
section
open Energy
theorem region_bound (i : ℕ) (j : Fin (i+1)) :
    ∃ L : ℝ, ∀ x, L ≤ Compression.offset (phases.comp (regionInclusion i j))
      (regionHomotopy i j) x :=
  compression_bound ((run i).tucked j) (phases.comp (regionInclusion i j))
    (fun _ => rfl) (stage_correct i j.castSucc) (stage_correct i j.succ)

/-- No ordinary one-dimensional class of a region is lost on completion. -/
theorem region_injective (i : ℕ) (j : Fin (i+1)) :
    Function.Injective (Energy.cells (phases.comp (regionInclusion i j))
      (degree i)).all.includeFinite.induced := by
  obtain ⟨_,h⟩ := region_bound i j
  exact Compression.transfer _ (regionHomotopy i j) h _
    ((regionIntermediate i j).cover.inclusion_injective (degree i))
end

-- EnergySeams
section

theorem binary (i : ℕ) : Energy.Binary phases (degree i) :=
  fun _ _ hu hv => ⟨Energy.excision phases (degree i) hu hv⟩

theorem refine_band (i : ℕ) : BandRefinement i := by
  intro j
  let A := bandGoodCover i j
  exact ⟨(A.totalEquiv (degree i)).trans (A.singularEquiv (degree i)).symm⟩

end

end Ambient
end
end WildKnot.Clasp.Parametric
