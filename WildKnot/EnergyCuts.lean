module

public import WildKnot.EnergyRestriction
public import WildKnot.ComplementSystem
public import WildKnot.PathBarCalibration
public import WildKnot.BoundedTorusClasp
public import WildKnot.SingularGoodOrdinary

@[expose] public section

/-!
# A block calculation in the completed complex of the limiting circle

Use the two-set Mayer–Vietoris injection separately at each seam.
The chain complex of a region is the part of the ambient complex on
simplices supported in that region. All coefficients on those parts
are inherited from one pair of phases on the limiting complement.
-/

namespace WildKnot
open Topology Set Module PathBar Chains
noncomputable section

namespace Energy
variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) (r : ℕ)

private theorem parts_eq {D : Cells} {U V : D.Part} (h₂ : U.S₂ = V.S₂)
    (h₁ : U.S₁ = V.S₁) (h₀ : U.S₀ = V.S₀) : U = V := by
  cases U
  cases V
  congr

theorem inter (U V : Set X) : (part p r U).inter (part p r V) = part p r (U ∩ V) :=
  parts_eq (Set.ext fun _ => subset_inter_iff.symm)
    (Set.ext fun _ => subset_inter_iff.symm) rfl

theorem all : part p r univ = (cells p r).all :=
  parts_eq (eq_univ_of_forall fun _ => subset_univ _)
    (eq_univ_of_forall fun _ => subset_univ _) rfl

def inclusionEquiv {Y : Type} [TopologicalSpace Y] {S T : Set Y}
    (q : C(↥T,Target)) (h : S ⊆ T) :
    (cells (q.comp (ContinuousMap.inclusion h)) r).all.H₁ ≃ₗ[Coeff]
      (part q r (Subtype.val ⁻¹' S)).H₁ := by
  have he : range (ContinuousMap.inclusion h) = Subtype.val ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · exact fun hx => ⟨⟨x.val,hx⟩,rfl⟩
  rw [← he]
  exact embeddingEquiv q r _ (IsEmbedding.inclusion h)

def Binary : Prop := ∀ U V : Set X, IsOpen U → IsOpen V →
  Nonempty (((part p r U).union (part p r V)).H₁ ≃ₗ[Coeff] (part p r (U ∪ V)).H₁)

end Energy

namespace Clasp.Ambient
open TubeLift TubeLift.Collar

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

end Clasp.Ambient
end
end WildKnot
