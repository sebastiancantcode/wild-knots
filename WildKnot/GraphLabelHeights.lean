module

public import WildKnot.GraphLabels

@[expose] public section

/-!
# Matching the two frames of a lifted simplex

A lifted simplex has a real longitude already. Its meridional coordinate
also has a canonical short lift about the branch at the chosen sample.
We compare both with the route lifts at the first vertex. The two
integral offsets give the Laurent multiplier for changing frames.
-/

namespace WildKnot.Cut.GraphBridge.Labels
noncomputable section
open Set WildKnot.Singular.PathModel
open WildKnot.Singular (faceMap)
open PathBar (angleRoutes real_lift concat_lift)
open unitInterval

namespace Meridian
open Energy (Target)
def height (x : Target) : ℝ :=
  (real_lift ContinuousMap.snd (angleRoutes.go x) (u := 0) (by simp)).choose

theorem route (x : Target) : ∃ a : Path (0:ℝ) (height x), ∀ t, (a t : Angle) =
    (angleRoutes.go x t).2 :=
  (real_lift ContinuousMap.snd (angleRoutes.go x) (u := 0) (by simp)).choose_spec

theorem height_coe (x : Target) : (height x : Angle) = x.2 := by
  obtain ⟨a,ha⟩ := route x
  simpa using ha 1

def turns {x y : Target} (a : Path x y) : ℤ :=
  Standard.winding ContinuousMap.snd (angleRoutes.close a)

/-- Closing an arbitrary path by the two chosen routes measures precisely
the endpoint discrepancy of the real lift starting at the chosen height. -/
theorem endpoint {x y : Target} (e : Path x y) {z : ℝ} (a : Path (height x) z)
    (ha : ∀ t, (a t : Angle) = (e t).2) :
    z = height y + (turns e : ℝ) := by
  obtain ⟨u,hu⟩ := route x
  obtain ⟨v,hv⟩ := route y
  have hz : (z : Angle) = y.2 := by simpa using ha 1
  let c : Path z (z - height y) :=
    { toFun := fun t => v.symm t + (z - height y)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hc (t : I) : (c t : Angle) = ((angleRoutes.go y).symm t).2 := by
    change ((v (unitInterval.symm t) + (z - height y) : ℝ) : Angle) =
      (angleRoutes.go y (unitInterval.symm t)).2
    rw [AddCircle.coe_add,AddCircle.coe_sub,hz,height_coe,sub_self,add_zero,hv]
  have he : angleRoutes.close e =
      Standard.loopClass (((angleRoutes.go x).trans e).trans (angleRoutes.go y).symm) := by
    unfold Standard.loopClass
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl
  let f : C(Target,Angle) := ContinuousMap.snd
  have hl := concat_lift f
    (concat_lift f (p := angleRoutes.go x) (q := e) (a := u) (d := a) hu ha)
    (q := (angleRoutes.go y).symm) (d := c) hc
  unfold turns
  rw [he,Standard.winding_lift _ _ ((u.trans a).trans c).toContinuousMap hl]
  change z = height y + (((u.trans a).trans c) 1 - ((u.trans a).trans c) 0)
  rw [Path.target,Path.source]
  abel

end Meridian

variable {η : ℝ} {X : Type} [TopologicalSpace X] {L : Data η}
    {p : C(X,Energy.Target)} (A : Labels L X p) {n : ℕ}

theorem integer_of_coe {a b : ℝ} (he : (a : Angle) = (b : Angle)) :
    a = b + (⌊a-b⌋ : ℤ) := by
  have hd : ((a-b : ℝ) : Angle) = 0 := by rw [AddCircle.coe_sub,he,sub_self]
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hd
  have h : a-b = (m:ℝ) := by simpa [zsmul_eq_mul] using hm.symm
  rw [h,Int.floor_intCast]
  linarith

def wide (i : Index L.full (n+1)) : C(Δ (n+1), ℝ) :=
  ⟨fun u => (i.val.val u.val).1,(i.val.cont.comp continuous_subtypeVal).fst⟩

def short (i : Index L.full (n+1)) : C(Δ (n+1), ℝ) :=
  let q := ContinuousMap.snd.comp (p.comp (A.base i))
  ⟨fun u => Orbit.representative (angle i) + Window.diff (q u - angle i),
    continuous_const.add (continuous_iff_continuousAt.mpr fun u =>
      (Window.diff_cont (by
        rw [← dist_eq_norm]
        change dist (p (A.base i u)).2 (L.phase (i.val.val (pick i))) < _
        rw [A.phase]
        exact (i.property.1.small _ u.property _ (pick_mem i)).trans (by norm_num))).comp_of_eq
      (q.continuous.continuousAt.sub continuousAt_const) rfl)⟩

theorem short_lift (i : Index L.full (n+1)) (u : Δ (n+1)) :
    (A.short i u : Angle) = (p (A.base i u)).2 := by
  change ((Orbit.representative (angle i) + Window.diff ((p (A.base i u)).2 - angle i) : ℝ) :
    Angle) = _
  rw [AddCircle.coe_add,Orbit.representative_coe,Window.diff_coe,add_sub_cancel]

theorem diff_rep (a b : Angle) (h : dist a b < 1/3) :
    Orbit.representative a + Window.diff (b-a) =
    Orbit.representative b + (Orbit.transport a b : ℝ) := by
  have hm := integer_of_coe (a := Orbit.representative a + Window.diff (b-a))
    (b := Orbit.representative b) (by
      rw [AddCircle.coe_add,Orbit.representative_coe,Orbit.representative_coe,
        Window.diff_coe,add_sub_cancel])
  generalize ⌊Orbit.representative a + Window.diff (b-a) - Orbit.representative b⌋ = k at hm
  have h₁ : |Window.diff (b-a)| < 1/3 := by rwa [Window.diff_norm,← dist_eq_norm,dist_comm]
  have h₂ := (Orbit.error_eq_dist a b).trans_lt h
  rw [abs_lt] at h₁ h₂
  have hl : (-1:ℤ) < k - Orbit.transport a b := by
    exact_mod_cast (show (-1:ℝ) < (k : ℝ) - Orbit.transport a b by linarith)
  have hu : k - Orbit.transport a b < (1:ℤ) := by
    exact_mod_cast (show (k : ℝ) - Orbit.transport a b < 1 by linarith)
  rwa [show Orbit.transport a b = k by omega]

theorem short_eq (i : Index L.full (n+1)) (u : Δ (n+1)) :
    A.short i u = Orbit.representative (p (A.base i u)).2 +
      (Orbit.transport (angle i) (p (A.base i u)).2 : ℝ) := by
  apply diff_rep
  change dist (angle i) (p (A.base i u)).2 < 1/3
  rw [A.phase]
  exact i.property.1.small _ (pick_mem i) _ u.property

theorem wide_face (i : Index L.full (n+2)) (k : Fin (n+2)) (u : Δ (n+1)) :
    wide i (faceMap k u) = wide (side i k) u + ((sidePair i k).2 : ℝ) := by
  have h := congrArg (fun (phi : Singular.Simplex Orbit.E (n+1)) => phi.val u.val) (side_shift i k)
  rw [Orbit.shift_val _ _ u.property] at h
  exact congrArg Prod.fst h.symm

theorem base_face (i : Index L.full (n+2)) (k : Fin (n+2)) (u : Δ (n+1)) :
    A.base i (faceMap k u) = A.base (side i k) u :=
  (ContinuousMap.congr_fun (A.face _ i k) u).symm

theorem phase_close (i : Index L.full (n+1)) (u : Δ (n+1)) :
    dist (angle i) (p (A.base i u)).2 < 1/3 := by
  rw [A.phase]
  exact i.property.1.small _ (pick_mem i) _ u.property

theorem short_face (i : Index L.full (n+2)) (k : Fin (n+2)) (u : Δ (n+1)) :
    A.short i (faceMap k u) = A.short (side i k) u + (twist i (side i k) : ℝ) := by
  have h : dist (angle i) (angle (side i k)) < 1/3 := by
    have h := A.phase_close i (faceMap k ⟨_,pick_mem (side i k)⟩)
    rw [A.base_face,A.phase] at h
    exact h
  have h' := A.phase_close i (faceMap k u)
  rw [A.base_face] at h'
  rw [A.short_eq,A.short_eq,A.base_face,← Orbit.cocycle h (A.phase_close (side i k) u) h',
    Int.cast_add]
  unfold twist
  abel

def sheet (i : Index L.full (n+1)) : ℤ :=
  ⌊wide i (vertex n) - Energy.height (p (A.base i (vertex n)))⌋

def meridian (i : Index L.full (n+1)) : ℤ :=
  ⌊A.short i (vertex n) - Meridian.height (p (A.base i (vertex n)))⌋

theorem sheet_eq (i : Index L.full (n+1)) :
    wide i (vertex n) = Energy.height (p (A.base i (vertex n))) + (A.sheet i : ℝ) :=
  integer_of_coe ((A.height _ i _).symm.trans (Energy.height_coe _).symm)

theorem meridian_eq (i : Index L.full (n+1)) :
    A.short i (vertex n) = Meridian.height (p (A.base i (vertex n))) + (A.meridian i : ℝ) :=
  integer_of_coe ((A.short_lift i _).trans (Meridian.height_coe _).symm)

def factor (r : ℕ) (i : Index L.full (n+1)) : Coeff :=
  MV.multiplier r (A.meridian i) (A.sheet i)

end
end WildKnot.Cut.GraphBridge.Labels
