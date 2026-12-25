module

public import WildKnot.PathBarLayer
public import WildKnot.BlockComparison
public import WildKnot.FramingTorus
public import WildKnot.TubeLiftPatternOpenCyclic

@[expose] public section

/-!
# Coefficients on every open overlap of an actual block

The chosen degree and scales now come from the constructed sequence.
Restricting the local system from either neighboring open region yields
the same loop holonomy as the projection from the overlap to its middle
torus. The latter projection gives a chain comparison with the torus.
-/

namespace WildKnot
noncomputable section

namespace PathBar.Total
variable {X W Y Z : Type} [TopologicalSpace X] [TopologicalSpace W]
    [TopologicalSpace Y] [TopologicalSpace Z]
    {b : X} {c : W} {p : C(Y,X)} {R : Routes b} {χ : Loops b →* Coeff}
    {q : C(Y,W)} {S : Routes c} {ψ : Loops c →* Coeff}

theorem Agree.precomp (h : Agree p R χ q S ψ) (f : C(Z,Y)) :
    Agree (p.comp f) R χ (q.comp f) S ψ :=
  fun _ a => h _ (a.map f.continuous)

end PathBar.Total

namespace Clasp
open TubeLift TubeLift.Collar PathBar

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

theorem overlap_agrees (j k : Fin (i+1)) (h : j.succ = k.castSucc) (sign : Bool) :
    ∀ x : band (stage i j.succ), ∀ p : Path x x,
      Total.transport ((regionProjection i j).comp (childMap i j))
          Wall.epi.routes (Wall.epi.localSystem (degree i) sign).χ p =
        Total.transport ((regionProjection i k).comp (parentMap i k))
          Wall.epi.routes (Wall.epi.localSystem (degree i) sign).χ
          (p.map (Homeomorph.setCongr (congrArg (fun n => band (stage i n)) h)).continuous) := by
  intro x p
  rw [child_agrees i j sign x p,parent_agrees i k sign]
  generalize j.succ = u at h x p ⊢
  subst u
  rfl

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

def comparison {A : MV.Chain} (h : Calibrated i p R χ sign)
    (cells : Carriers i) (total : MV.Into cells.D.all.complex A)
    (layers : ∀ j, MV.Into (onRegion i p R χ j) (cells.onRegion (region i j)).complex)
    (bands : ∀ j, MV.Into (cells.onRegion (band (stage i j))).complex (onBand i p R χ j)) :
    ComparisonData i A where
  cells := cells
  sign := sign
  total := total
  onLayer j := (h j).symm.into.trans (layers j)
  onBand j := (bands j).trans ((on_band i p R χ sign h j).into.trans (bandInto i j sign))

end Ambient
end Clasp
end
end WildKnot
