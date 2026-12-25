module

public import WildKnot.TubeLiftPatternLayer
public import WildKnot.PathBarScale
public import WildKnot.PathBarClasp
public import WildKnot.FramingCyclic

@[expose] public section

/-!
# The layer as a cyclic cover, with boundary maps

Coordinates in the parent chart remove the outside scaling by a
homeomorphism. In the resulting cyclic cover, the small inner boundary
can be expanded back to the original framed boundary without meeting
the lifted core. The parent boundary does not move.
-/

namespace WildKnot.Clasp.Cyclic
open TubeLift TubeLift.Collar Standard Framing Topology Set unitInterval
noncomputable section

variable (r : ℕ) [NeZero r]

/-- The two descriptions of the cyclic cover have the same underlying points. -/
def asLift : Upstairs r ≃ₜ Outside (tube.lift r) :=
  Homeomorph.setCongr (complement_lift r)

variable (τ : Framing) (a b : Scale)

theorem in_scaled_iff (p : Solid) :
    p ∈ Lift.cover r ⁻¹' exterior ↔ stretch b p ∉ range ((tube.insert r τ a b).comp axis) := by
  rw [complement_lift]
  change p ∉ range ((tube.lift r).comp axis) ↔ _
  apply not_congr
  constructor
  · rintro ⟨u,rfl⟩
    exact ⟨u,(stretch_axis (NeZero.pos r) τ a b u).symm⟩
  · rintro ⟨u,h⟩
    exact ⟨u,(stretch b).injective ((stretch_axis (NeZero.pos r) τ a b u).trans h)⟩

def stretchComplement : Upstairs r ≃ₜ Outside (tube.insert r τ a b) :=
  (stretch b).subtype (in_scaled_iff r τ a b)

variable {s t : Stage}
    (he : t.chart = s.chart.comp (tube.insert r τ a b)) (ht : HasInterior t.chart)
    (hf : HasInterior (tube.insert r τ a b))

def between (he : t.chart = s.chart.comp (tube.insert r τ a b)) (ht : HasInterior t.chart)
    (hf : HasInterior (tube.insert r τ a b)) :
    ContinuousMap.HomotopyEquiv (layer s t) (Upstairs r) :=
  (layerEquiv he ht (tube.insert_emb (NeZero.pos r) τ a b) hf).trans
    (stretchComplement r τ a b).symm.toHomotopyEquiv

theorem between_val (x : layer s t) :
    ((between r τ a b he ht hf).toFun x).val = (stretch b).symm (read s t x) := rfl

theorem between_outer (x : Boundary) :
    ((between r τ a b he ht hf).toFun (outerWall he (tube.insert_inside r τ a b) x)).val = x.val := by
  rw [between_val]
  apply (stretch b).symm_apply_eq.mpr
  rw [stretch_fixed _ _ x.property]
  exact read_eq _ _ rfl

theorem between_inner (x : Boundary) :
    ((between r τ a b he ht hf).toFun (innerWall he ht x)).val =
      tube.lift r (a.map (τ.change x.val)) := by
  rw [between_val]
  apply (stretch b).symm_apply_eq.mpr
  rw [stretch_lift b (NeZero.pos r)]
  refine read_eq _ _ ?_
  change t.chart x.val = _
  rw [he]
  rfl

/-- Forgetting the inner radial compression does not change the peripheral map
up to homotopy. -/
theorem radial_scale (x : Boundary) : radial 1 (a.map x.val) = x.val := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change factor 1 (a.g x.val.2) • (a.g x.val.2).val = x.val.2.val
  rw [factor,Radial.scale,norm_smul,Real.norm_of_nonneg (Radial.positive a).le,
    x.property,mul_one,Set.Icc.coe_one,sub_self,zero_add,one_div]
  exact inv_smul_smul₀ (Radial.positive a).ne' _

theorem scaled_ne (x : Boundary) : (a.map x.val).2.val ≠ 0 := by
  change (a.g x.val.2).val ≠ 0
  rw [Radial.scale]
  exact smul_ne_zero (Radial.positive a).ne'
    (norm_ne_zero_iff.mp (x.property.symm ▸ one_ne_zero))

def adjust : C(I × Boundary,Outside (tube.lift r)) where
  toFun p := ⟨tube.lift r (radial p.1 (a.map p.2.val)),by
    rw [outside_iff _ (tube.embeds (NeZero.pos r))]
    exact remains (scaled_ne a p.2) _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (tube.lift r).continuous.comp (radial_cont continuous_fst
      (a.map.continuous.comp (continuous_subtypeVal.comp continuous_snd)) (fun p => scaled_ne a p.2))

variable (n : ℤ)

def unscale (he : t.chart = s.chart.comp (tube.insert r (θ n) a b))
    (ht : HasInterior t.chart) (hf : HasInterior (tube.insert r (θ n) a b)) :
    ContinuousMap.Homotopy
      ((asLift r).toContinuousMap.comp
        ((between r (θ n) a b he ht hf).toFun.comp (innerWall he ht)))
      (framed (tube.lift r) (tube.embeds (NeZero.pos r)) n) where
  toContinuousMap := (adjust r a).comp
    ⟨fun p => (p.1,onBoundary n p.2), continuous_fst.prodMk ((onBoundary n).continuous.comp continuous_snd)⟩
  map_zero_left x := by
    apply Subtype.ext
    change tube.lift r (radial 0 (a.map (onBoundary n x).val)) =
      ((between r (θ n) a b he ht hf).toFun (innerWall he ht x)).val
    rw [initial,between_inner]
    rfl
  map_one_left x := by
    apply Subtype.ext
    change tube.lift r (radial 1 (a.map (onBoundary n x).val)) = _
    rw [radial_scale]
    rfl

end
end WildKnot.Clasp.Cyclic
