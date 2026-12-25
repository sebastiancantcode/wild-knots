module

public import WildKnot.GraphLabelHeights

@[expose] public section

/-!
# The change of frame preserves incidences and the filtration

Longitude offsets are measured in deck units. Meridional offsets use the
unique short branch of the phase on a small simplex. Both addition laws
apply to each individual face, including repeated face labels.
-/

namespace WildKnot.Cut.GraphBridge.Labels
noncomputable section
open Set WildKnot.Singular.PathModel
open WildKnot.Singular (faceMap)
open PathBar (angleRoutes)
variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data η}
    {p : C(X,Energy.Target)} (A : Labels L X p) {n : ℕ}

def segmentImage (i : Index L.full (n+1)) (u : Δ (n+1)) :=
  (segment (vertex n) u).map (p.comp (A.base i)).continuous

theorem wide_shift (i : Index L.full (n+1)) (u : Δ (n+1)) :
    wide i u - (A.sheet i : ℝ) = Energy.height (p (A.base i u)) +
      (Energy.turns (A.segmentImage i u) : ℝ) := by
  let γ := segment (vertex n) u
  let a : Path (Energy.height (p (A.base i (vertex n)))) (wide i u - (A.sheet i : ℝ)) := {
    toFun t := wide i (γ t) - (A.sheet i : ℝ)
    continuous_toFun := ((wide i).continuous.comp γ.continuous).sub continuous_const
    source' := by rw [Path.source,A.sheet_eq,add_sub_cancel_right]
    target' := by rw [Path.target] }
  apply Energy.endpoint (A.segmentImage i u) a
  intro t
  change ((wide i (γ t) - (A.sheet i : ℝ) : ℝ) : Angle) = (p (A.base i (γ t))).1
  rw [AddCircle.coe_sub,A.height]
  simp [wide]

theorem short_shift (i : Index L.full (n+1)) (u : Δ (n+1)) :
    A.short i u - (A.meridian i : ℝ) = Meridian.height (p (A.base i u)) +
      (Meridian.turns (A.segmentImage i u) : ℝ) := by
  let γ := segment (vertex n) u
  let a : Path (Meridian.height (p (A.base i (vertex n)))) (A.short i u - (A.meridian i : ℝ)) := {
    toFun t := A.short i (γ t) - (A.meridian i : ℝ)
    continuous_toFun := ((A.short i).continuous.comp γ.continuous).sub continuous_const
    source' := by rw [Path.source,A.meridian_eq,add_sub_cancel_right]
    target' := by rw [Path.target] }
  apply Meridian.endpoint (A.segmentImage i u) a
  intro t
  change ((A.short i (γ t) - (A.meridian i : ℝ) : ℝ) : Angle) = (p (A.base i (γ t))).2
  simp [A.short_lift]

theorem deck_factor (i : Index L.full (n+2)) (k : Fin (n+2)) :
    A.sheet i + Energy.turns (A.segmentImage i (faceMap k (vertex n))) =
      A.sheet (side i k) + (sidePair i k).2 := by
  have h := A.wide_shift i (faceMap k (vertex n))
  rw [wide_face,A.sheet_eq,A.base_face] at h
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,Int.cast_add]
  linarith

theorem twist_factor (i : Index L.full (n+2)) (k : Fin (n+2)) :
    A.meridian i + Meridian.turns (A.segmentImage i (faceMap k (vertex n))) =
      A.meridian (side i k) + twist i (side i k) := by
  have h := A.short_shift i (faceMap k (vertex n))
  rw [A.short_face,A.meridian_eq,A.base_face] at h
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,Int.cast_add]
  linarith

theorem incidence_factor (r : ℕ) (i : Index L.full (n+2)) (k : Fin (n+2)) :
    A.factor r i * Energy.character r
      (route angleRoutes (p.comp (A.base i)) (faceMap k (vertex n))) =
      A.factor r (side i k) * MV.multiplier r (twist i (side i k)) (sidePair i k).2 := by
  change MV.multiplier r _ _ * MV.multiplier r
      (Meridian.turns (A.segmentImage i (faceMap k (vertex n))))
      (Energy.turns (A.segmentImage i (faceMap k (vertex n)))) =
      MV.multiplier r _ _ * _
  rw [← MV.multiplier_add,← MV.multiplier_add,A.deck_factor,A.twist_factor]

theorem profile_value (P : Energy.Adaptive.Profile p n)
    (i : Index L.full (n+1)) (u : Δ (n+1)) :
    wide i u = P.L (A.base i) u + (A.sheet i : ℝ) := by
  rw [Energy.Adaptive.shift]
  exact sub_eq_iff_eq_add.mp (A.wide_shift i u)

theorem profile_min (P : Energy.Adaptive.Profile p n) (i : Index L.full (n+1)) :
    Orbit.floorHeight i.val = P.lo (A.base i) + (A.sheet i : ℝ) := by
  have hm := least i.property.2.1
  obtain ⟨u,hu,hmin⟩ := hm.1
  obtain ⟨v,hv⟩ := P.attain (A.base i)
  apply le_antisymm
  · rw [hv,← A.profile_value]
    exact hm.2 ⟨v.val,v.property,rfl⟩
  · rw [← hmin]
    change _ ≤ wide i ⟨u,hu⟩
    rw [A.profile_value P]
    exact add_le_add_left (P.le _ _) _

def zeroProfile (p : C(X,Energy.Target)) : Energy.Adaptive.Profile p 0 where
  L φ := ContinuousMap.const _ (Energy.height (p (point φ)))
  lo φ := Energy.height (p (point φ))
  lifts φ u := by rw [unique_vertex u]; exact Energy.height_coe _
  start _ := rfl
  le _ _ := le_rfl
  attain _ := ⟨vertex 0,rfl⟩

theorem weight_factor (P : Energy.Adaptive.Profile p n) (r : ℕ)
    (i : Index L.full (n+1)) :
    P.lo (A.base i) * r + ((A.factor r i).order : ℝ) = weight r i := by
  rw [factor,MV.multiplier_order,Int.cast_mul,Int.cast_natCast,weight,A.profile_min P]
  ring

end
end WildKnot.Cut.GraphBridge.Labels
