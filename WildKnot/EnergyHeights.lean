module

public import WildKnot.PathBarHeight
public import WildKnot.PathBarWinding
public import WildKnot.SubcomplexGaugeAngles

@[expose] public section

/-!
# Heights for all singular edges and triangles

Use the angular lift along the fixed route from the origin of the
two-torus as the initial height of a vertex. Thus the route used to
define a twisted face map is also the route used for its filtration.
No smallness condition is placed on individual singular simplices.
-/

namespace WildKnot.Energy
open PathBar PathBar.Triangle Topology unitInterval Chains.AngularChange
noncomputable section

abbrev Target := Angle × Angle

def height (x : Target) : ℝ :=
  (real_lift ContinuousMap.fst (angleRoutes.go x) (u := 0) (by simp)).choose

theorem route (x : Target) : ∃ a : Path (0:ℝ) (height x), ∀ t, (a t : Angle) =
    (angleRoutes.go x t).1 :=
  (real_lift ContinuousMap.fst (angleRoutes.go x) (u := 0) (by simp)).choose_spec

theorem height_coe (x : Target) : (height x : Angle) = x.1 := by
  obtain ⟨a,ha⟩ := route x
  simpa using ha 1

def turns {x y : Target} (a : Path x y) : ℤ :=
  Standard.winding ContinuousMap.fst (angleRoutes.close a)

/-- Closing an arbitrary path by the two chosen routes measures precisely
the endpoint discrepancy of the real lift starting at the chosen height. -/
theorem endpoint {x y : Target} (e : Path x y) {z : ℝ} (a : Path (height x) z)
    (ha : ∀ t, (a t : Angle) = (e t).1) :
    z = height y + (turns e : ℝ) := by
  obtain ⟨u,hu⟩ := route x
  obtain ⟨v,hv⟩ := route y
  have hz : (z : Angle) = y.1 := by simpa using ha 1
  let c : Path z (z - height y) :=
    { toFun := fun t => v.symm t + (z - height y)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hc (t : I) : (c t : Angle) = ((angleRoutes.go y).symm t).1 := by
    change ((v (unitInterval.symm t) + (z - height y) : ℝ) : Angle) =
      (angleRoutes.go y (unitInterval.symm t)).1
    rw [AddCircle.coe_add,AddCircle.coe_sub,hz,height_coe,sub_self,add_zero,hv]
  have he : angleRoutes.close e =
      Standard.loopClass (((angleRoutes.go x).trans e).trans (angleRoutes.go y).symm) := by
    unfold Standard.loopClass
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl
  let f : C(Target,Angle) := ContinuousMap.fst
  have hl := concat_lift f
    (concat_lift f (p := angleRoutes.go x) (q := e) (a := u) (d := a) hu ha)
    (q := (angleRoutes.go y).symm) (d := c) hc
  unfold turns
  rw [he,Standard.winding_lift _ _ ((u.trans a).trans c).toContinuousMap hl]
  change z = height y + (((u.trans a).trans c) 1 - ((u.trans a).trans c) 0)
  rw [Path.target,Path.source]
  abel

variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) {x y : X}

def edgeEnd (e : Path x y) : ℝ :=
  (real_lift (ContinuousMap.fst.comp p) e (height_coe (p x))).choose

def lift (e : Path x y) : Path (height (p x)) (edgeEnd p e) :=
  (real_lift (ContinuousMap.fst.comp p) e (height_coe (p x))).choose_spec.choose

theorem lifts (e : Path x y) (t : I) : (lift p e t : Angle) = (p (e t)).1 :=
  (real_lift (ContinuousMap.fst.comp p) e (height_coe (p x))).choose_spec.choose_spec t

theorem edgeEnd_eq (e : Path x y) :
    edgeEnd p e = height (p y) + (turns (e.map p.continuous) : ℝ) :=
  endpoint (e.map p.continuous) (lift p e) (lifts p e)

def edgeMin (e : Path x y) : ℝ := minimum (lift p e).toContinuousMap

theorem edge_le (e : Path x y) (t : I) : edgeMin p e ≤ lift p e t :=
  minimum_le (lift p e).toContinuousMap t

theorem edge_left (e : Path x y) : edgeMin p e ≤ height (p x) := by
  simpa using edge_le p e 0

theorem edge_right (e : Path x y) :
    edgeMin p e ≤ height (p y) + (turns (e.map p.continuous) : ℝ) := by
  simpa [edgeEnd_eq] using edge_le p e 1

variable (f : C(Δ,X))

def plane : C(Δ,ℝ) :=
  (triangle_lift (ContinuousMap.fst.comp (p.comp f)) _ (height_coe (p (f (e₀₁ 0))))).choose

theorem plane_lift (z : Δ) : (plane p f z : Angle) = (p (f z)).1 :=
  (triangle_lift (ContinuousMap.fst.comp (p.comp f)) _ (height_coe (p (f (e₀₁ 0))))).choose_spec.1 z

theorem plane_source : plane p f (e₀₁ 0) = height (p (f (e₀₁ 0))) :=
  (triangle_lift (ContinuousMap.fst.comp (p.comp f)) _ (height_coe (p (f (e₀₁ 0))))).choose_spec.2

def floor : ℝ := plane p f (triangle_min (plane p f)).choose

theorem floor_le (z : Δ) : floor p f ≤ plane p f z :=
  (triangle_min (plane p f)).choose_spec z

theorem offset_edge (e : Path x y) (b : C(I,Δ)) (eq : ∀ t, f (b t) = e t) (t : I) :
    plane p f (b t) - lift p e t = plane p f (b 0) - height (p x) := by
  let d := (plane p f).comp b - (lift p e).toContinuousMap
  have hd (v) : (d v : Angle) = 0 := by
    change ((plane p f (b v) - lift p e v : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,plane_lift,lifts,eq,sub_self]
  obtain ⟨n,hn⟩ := period_exists d hd
  have he := (hn t).trans (hn 0).symm
  change _ = plane p f (b 0) - lift p e 0 at he
  rw [Path.source] at he
  exact he

theorem floor_edge (e : Path x y) (b : C(I,Δ)) (eq : ∀ t, f (b t) = e t) :
    floor p f ≤ edgeMin p e + (plane p f (b 0) - height (p x)) := by
  obtain ⟨t,ht⟩ := min_attained (lift p e).toContinuousMap
  change edgeMin p e = lift p e t at ht
  rw [ht,← offset_edge p f e b eq t,add_sub_cancel]
  exact floor_le _ _ _

theorem floor_p : floor p f ≤ edgeMin p (Triangle.p f) := by
  simpa [plane_source] using floor_edge p f (Triangle.p f) e₀₁ (fun _ => rfl)

theorem floor_u : floor p f ≤ edgeMin p (Triangle.u f) := by
  have e : e₀₂ 0 = e₀₁ 0 := rfl
  simpa [e,plane_source] using floor_edge p f (Triangle.u f) e₀₂ (fun _ => rfl)

theorem floor_q : floor p f ≤ edgeMin p (Triangle.q f) +
    (turns ((Triangle.p f).map p.continuous) : ℝ) := by
  have he := offset_edge p f (Triangle.p f) e₀₁ (fun _ => rfl) 1
  rw [plane_source,Path.target,edgeEnd_eq] at he
  have h := floor_edge p f (Triangle.q f) e₁₂ (fun _ => rfl)
  rw [show e₁₂ 0 = e₀₁ 1 from rfl] at h
  linarith

end
end WildKnot.Energy
