module

public import WildKnot.EnergyBoundaries
public import WildKnot.PathBarHomotopy

@[expose] public section

/-!
# Filtration bounds under a homotopy compression

Let the map from a space into a subspace, followed by the inclusion,
be homotopic to the identity. The change in the real angular lift along
each track is a continuous function of the starting point. A lower bound
on that function bounds the change of the minimum over every simplex.
Here the order of the coefficient contributed by the track is essential,
since the endpoint lifts are computed using arbitrary reference routes.
-/

namespace WildKnot.Energy.Compression
open PathBar PathBar.Total Chains.AngularChange unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Target)) {i : C(Y,X)} {f : C(X,Y)}
    (H : (ContinuousMap.id X).Homotopy (i.comp f))

def offset (x : X) := edgeEnd p (H.evalAt x) - height (p x)

theorem offset_eq (x : X) (a : C(I,ℝ)) (ha : a 0 = 0)
    (he : ∀ t, (a t : Angle) = (p (H (t,x))).1 - (p x).1) :
    offset p H x = a 1 := by
  let d : C(I,ℝ) := ⟨fun t => lift p (H.evalAt x) t - height (p x) - a t, by fun_prop⟩
  have hd (t) : (d t : Angle) = 0 := by
    change ((lift p (H.evalAt x) t - height (p x) - a t : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,AddCircle.coe_sub,lifts,height_coe,he]
    exact sub_self _
  obtain ⟨_,h⟩ := period_exists d hd
  have hh := (h 1).trans (h 0).symm
  change lift p (H.evalAt x) 1 - height (p x) - a 1 =
    lift p (H.evalAt x) 0 - height (p x) - a 0 at hh
  rw [Path.source,Path.target,ha,sub_zero] at hh
  exact sub_eq_zero.mp (hh.trans (sub_self _))

theorem offset_cont : Continuous (offset p H) := by
  let d : C(I × X,Angle) := ⟨fun z => (p (H z)).1 - (p z.2).1,by fun_prop⟩
  let c := AddCircle.isCoveringMap_coe (1:ℝ)
  have h₀ (x : X) : d (0,x) = ((0 : C(X,ℝ)) x : Angle) := by
    change (p (H (0,x))).1 - (p x).1 = ((0:ℝ) : Angle)
    rw [H.apply_zero,ContinuousMap.id_apply,sub_self,AddCircle.coe_zero]
  let L := c.liftHomotopy d 0 h₀
  have he : offset p H = fun x => L (1,x) := by
    funext x
    exact offset_eq p H x ⟨fun t => L (t,x),L.continuous.comp
      (continuous_id.prodMk continuous_const)⟩
      (c.liftHomotopy_zero d 0 h₀ x)
      (fun t => congrFun (c.liftHomotopy_lifts d 0 h₀) (t,x))
  rw [he]
  exact L.continuous.comp (continuous_const.prodMk continuous_id)

theorem offset_coe (x : X) : (offset p H x : Angle) = (p (i (f x))).1 - (p x).1 := by
  have h := lifts p (H.evalAt x) 1
  rw [Path.target,Path.target] at h
  rw [offset,AddCircle.coe_sub,h,height_coe]
  rfl

theorem offset_formula (x : X) :
    height (p x) + offset p H x =
      height ((p.comp i) (f x)) + (turns ((H.evalAt x).map p.continuous) : ℝ) := by
  rw [offset,add_sub_cancel,edgeEnd_eq]
  rfl

variable {L : ℝ} (hb : ∀ x, L ≤ offset p H x)

include hb in
theorem arrow_change {x y : X} (e : Path x y) :
    edgeMin p e + L ≤ edgeMin (p.comp i) (e.map f.continuous) +
      (turns ((H.evalAt x).map p.continuous) : ℝ) := by
  let d : C(I,ℝ) := ⟨fun t => lift p e t + offset p H (e t) -
    lift (p.comp i) (e.map f.continuous) t, by
      have := offset_cont p H
      fun_prop⟩
  have hd (t) : (d t : Angle) = 0 := by
    change ((lift p e t + offset p H (e t) -
      lift (p.comp i) (e.map f.continuous) t : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,AddCircle.coe_add,lifts,lifts,offset_coe,add_sub_cancel]
    exact sub_self _
  obtain ⟨_,h⟩ := period_exists d hd
  obtain ⟨t,ht⟩ := min_attained (lift (p.comp i) (e.map f.continuous)).toContinuousMap
  change edgeMin (p.comp i) (e.map f.continuous) =
    lift (p.comp i) (e.map f.continuous) t at ht
  have he := (h t).trans (h 0).symm
  change _ - _ = lift p e 0 + offset p H (e 0) -
    lift (p.comp i) (e.map f.continuous) 0 at he
  rw [Path.source,Path.source,Path.source,offset_formula,add_sub_cancel_left] at he
  rw [ht,← he,add_sub_cancel]
  exact add_le_add (edge_le p e t) (hb _)

include hb in
theorem face_change (a : C(Δ,X)) :
    floor p a + L ≤ floor (p.comp i) (f.comp a) +
      (turns ((H.evalAt (a (Triangle.e₀₁ 0))).map p.continuous) : ℝ) := by
  let : ConnectedSpace Δ := Triangle.onto.connectedSpace Triangle.collapse.continuous
  let d : C(Δ,ℝ) := ⟨fun t => plane p a t + offset p H (a t) -
    plane (p.comp i) (f.comp a) t, by
      have := offset_cont p H
      fun_prop⟩
  have hd (t) : (d t : Angle) = 0 := by
    change ((plane p a t + offset p H (a t) -
      plane (p.comp i) (f.comp a) t : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,AddCircle.coe_add,plane_lift,plane_lift,offset_coe,add_sub_cancel]
    exact sub_self _
  obtain ⟨_,h⟩ := period_exists d hd
  let z := (triangle_min (plane (p.comp i) (f.comp a))).choose
  have he := (h z).trans (h (Triangle.e₀₁ 0)).symm
  change _ - _ = plane p a (Triangle.e₀₁ 0) + offset p H (a (Triangle.e₀₁ 0)) -
    plane (p.comp i) (f.comp a) (Triangle.e₀₁ 0) at he
  rw [plane_source,plane_source,offset_formula,ContinuousMap.comp_apply f,add_sub_cancel_left] at he
  rw [← he]
  change _ ≤ plane (p.comp i) (f.comp a) z + (_ - _)
  rw [add_sub_cancel]
  exact add_le_add (floor_le p a z) (hb _)

variable (r : ℕ)

def ordinary := Retraction.forward p angleRoutes (character r) i f H

include hb in
theorem bound₀ (x : X) (y : Y) :
    (ordinary p H r).f₀ (Finsupp.single x 1) y ≠ 0 →
      wt₀ p r x + L*r ≤ wt₀ (p.comp i) r y +
        (((ordinary p H r).f₀ (Finsupp.single x 1) y).order : ℝ) := by
  change Weighted.onVertices f (Prism.weight p angleRoutes (character r) H) (vertex x) y ≠ 0 →
    _ ≤ _ + ((Weighted.onVertices f (Prism.weight p angleRoutes (character r) H)
      (vertex x) y).order : ℝ)
  rw [Weighted.vertex_formula]
  have h : Good (wt₀ p r x + L*r) (wt₀ (p.comp i) r) (fun _ => True)
      (Prism.weight p angleRoutes (character r) H x • vertex (f x)) := by
    apply Good.mul trivial
    rw [Prism.weight,transport_order,wt₀,wt₀,← add_mul,← add_mul,← offset_formula]
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (hb x)) (Nat.cast_nonneg _)
  exact fun hy => (h y hy).2

include hb in
theorem bound₁ (a : Arrow X) (b : Arrow Y) :
    (ordinary p H r).f₁ (Finsupp.single a 1) b ≠ 0 →
      wt₁ p r a + L*r ≤ wt₁ (p.comp i) r b +
        (((ordinary p H r).f₁ (Finsupp.single a 1) b).order : ℝ) := by
  change Weighted.onArrows f (Prism.weight p angleRoutes (character r) H) (arrow a.p) b ≠ 0 →
    _ ≤ _ + ((Weighted.onArrows f (Prism.weight p angleRoutes (character r) H)
      (arrow a.p) b).order : ℝ)
  rw [Weighted.arrow_formula]
  have h : Good (wt₁ p r a + L*r) (wt₁ (p.comp i) r) (fun _ => True)
      (Prism.weight p angleRoutes (character r) H a.start • arrow (a.p.map f.continuous)) := by
    apply Good.mul trivial
    rw [Prism.weight,transport_order,wt₁,wt₁,← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (arrow_change p H hb a.p) (Nat.cast_nonneg _)
  exact fun hy => (h b hy).2

include hb in
theorem bound₂ (a : C(Δ,X)) (b : C(Δ,Y)) :
    (ordinary p H r).f₂ (Finsupp.single a 1) b ≠ 0 →
      wt₂ p r a + L*r ≤ wt₂ (p.comp i) r b +
        (((ordinary p H r).f₂ (Finsupp.single a 1) b).order : ℝ) := by
  change Weighted.onFaces f (Prism.weight p angleRoutes (character r) H) (simplex a) b ≠ 0 →
    _ ≤ _ + ((Weighted.onFaces f (Prism.weight p angleRoutes (character r) H)
      (simplex a) b).order : ℝ)
  rw [Weighted.face_formula]
  have h : Good (wt₂ p r a + L*r) (wt₂ (p.comp i) r) (fun _ => True)
      (Prism.weight p angleRoutes (character r) H (a (Triangle.e₀₁ 0)) • simplex (f.comp a)) := by
    apply Good.mul trivial
    rw [Prism.weight,transport_order,wt₂,wt₂,← add_mul,← add_mul]
    exact mul_le_mul_of_nonneg_right (face_change p H hb a) (Nat.cast_nonneg _)
  exact fun hy => (h b hy).2

end
end WildKnot.Energy.Compression
