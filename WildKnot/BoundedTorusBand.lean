module

public import WildKnot.BoundedTorusCharts
public import WildKnot.TubeLiftPatternBand

@[expose] public section

/-!
# A finite good cover on each open band of the nested tubes

The radial coordinate identifies the band with a torus times an open
interval. The axis angle extends continuously through the whole chart,
so in particular to both ends of the interval. No extension of the
meridian phase is needed.
-/

namespace WildKnot.TubeLift.Collar
open Set Framing Energy
noncomputable section

abbrev Radii := Ioo (3/4:ℝ) 1
abbrev ClosedRadii := Icc (3/4:ℝ) 1

theorem valid_radius {r : ℝ} (hr : r ∈ ClosedRadii) : 0 ≤ r ∧ r ≤ 1 :=
  ⟨(by norm_num : (0:ℝ) ≤ 3/4).trans hr.1,hr.2⟩

def closedBandPoint : C(Boundary × ↥ClosedRadii,Solid) where
  toFun p := atRadius p.2.val (valid_radius p.2.property) p.1
  continuous_toFun := continuous_fst.subtypeVal.fst.prodMk
    ((continuous_snd.subtypeVal.smul continuous_fst.subtypeVal.snd.subtypeVal).subtype_mk _)

def bandPoint (p : Boundary × ↥Radii) :=
  closedBandPoint (p.1,⟨p.2.val,Ioo_subset_Icc_self p.2.property⟩)

theorem bandPoint_cont : Continuous bandPoint :=
  closedBandPoint.continuous.comp
    (continuous_fst.prodMk ((continuous_subtypeVal.comp continuous_snd).subtype_mk _))

theorem bandPoint_norm (p : Boundary × ↥Radii) : ‖(bandPoint p).2.val‖ = p.2.val :=
  norm_atRadius _ (valid_radius (Ioo_subset_Icc_self p.2.property)) p.1

variable (s : Stage)

/-- Product coordinates with the radial variable retained. -/
def bandChart : ↥(band s) ≃ₜ Boundary × ↥Radii where
  toFun x := (orient s x,⟨‖(coords s x).2.val‖,coord_bounds s x⟩)
  invFun p := ⟨s.chart (bandPoint p),(in_band s _).mpr (by
    rw [bandPoint_norm]
    exact p.2.property)⟩
  left_inv x := by
    apply Subtype.ext
    refine (congrArg s.chart ?_).trans (chart_unpack s (band_in s) x)
    refine Prod.ext rfl (Subtype.ext ?_)
    change ‖(coords s x).2.val‖ • (factor 1 (coords s x).2 • (coords s x).2.val) = _
    simp [factor,norm_ne_zero_iff.mpr (coord_ne s x)]
  right_inv p := by
    let x : band s := ⟨s.chart (bandPoint p),(in_band s _).mpr (by
      rw [bandPoint_norm]
      exact p.2.property)⟩
    have he : coords s x = bandPoint p := s.emb.injective (chart_unpack s _ _)
    apply Prod.ext
    · apply Subtype.ext
      change radial 1 (coords s x) = p.1.val
      rw [he]
      refine Prod.ext rfl (Subtype.ext ?_)
      change factor 1 (bandPoint p).2 • (p.2.val • p.1.val.2.val) = _
      have hn : p.2.val ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ) < 3/4).trans p.2.property.1)
      rw [factor,bandPoint_norm]
      simp [hn]
    · apply Subtype.ext
      change ‖(coords s x).2.val‖ = p.2.val
      rw [he,bandPoint_norm]
  continuous_toFun := (orient s).continuous.prodMk
    ((continuous_subtypeVal.comp (coords s).continuous.snd).norm.subtype_mk _)
  continuous_invFun := (s.chart.continuous.comp bandPoint_cont).subtype_mk _

def bandParameters : ↥(band s) ≃ₜ Target × ↥Radii :=
  (bandChart s).trans (parameter.symm.prodCongr (Homeomorph.refl _))

def goodCover (p : C(↥(band s),Target)) (f : C(Solid,Angle))
    (he : ∀ x, (p x).1 = f (coords s x)) : GoodCover p := by
  let F : C(Target × ↥ClosedRadii,Angle) :=
    f.comp (closedBandPoint.comp
      ⟨fun x => (parameter x.1,x.2),
        (parameter.continuous.comp continuous_fst).prodMk continuous_snd⟩)
  apply GoodCover.collar p (convex_Ioo _ _) Ioo_subset_Icc_self (bandParameters s) F
  intro z
  rw [he]
  apply congrArg f
  exact s.emb.injective (chart_unpack _ _ _)

end
end WildKnot.TubeLift.Collar
