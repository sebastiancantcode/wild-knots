module

public import WildKnot.SingularChart
public import WildKnot.EnergyHeights

@[expose] public section

/-!
# Height loss in an angular chart

A locally chosen real lift of the phase need not agree with the chosen
vertex heights. Its difference with the anchored lift is constant on each
simplex. The oscillation bound on the chart therefore bounds the loss at a
cone simplex, regardless of the winding of the reference routes.
-/

namespace WildKnot.Energy
noncomputable section
open Set PathBar PathBar.Total Chains.AngularChange

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {U : Set X} {M : ℝ}
    {p : C(X,Target)} {g : C(↥U,ℝ)}
    (hg : ∀ x, (g x : Angle) = (p x.val).1)
    (hb : ∀ x y, g x - g y ≤ M)

include hg hb

theorem local_loss [ConnectedSpace Y] (f : C(Y,X)) (hf : range f ⊆ U)
    (l : C(Y,ℝ)) (hl : ∀ y, (l y : Angle) = (p (f y)).1) (x y : Y) :
    l x - M ≤ l y := by
  let u : C(Y,↥U) := ⟨fun z => ⟨f z,hf (mem_range_self z)⟩,
    Continuous.subtype_mk f.continuous _⟩
  let d := l - g.comp u
  have hd (z : Y) : (d z : Angle) = 0 := by
    change ((l z - g (u z) : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,hl,hg]
    exact sub_self _
  obtain ⟨_,he⟩ := period_exists d hd
  have e := (he x).trans (he y).symm
  change l x - g (u x) = l y - g (u y) at e
  linarith [hb (u x) (u y)]

theorem edge_loss {x y : X} {e : Path x y} (he : range e ⊆ U) :
    height (p x) - M ≤ edgeMin p e := by
  obtain ⟨t,ht⟩ := min_attained (lift p e).toContinuousMap
  have h := local_loss hg hb e.toContinuousMap he (lift p e).toContinuousMap (lifts p e) 0 t
  rw [edgeMin,ht]
  change lift p e 0 - M ≤ lift p e t at h
  rw [Path.source] at h
  exact h

theorem triangle_loss {f : C(Δ,X)} (hf : range f ⊆ U) :
    height (p (f (Triangle.e₀₁ 0))) - M ≤ floor p f := by
  let : ConnectedSpace Δ := Triangle.onto.connectedSpace Triangle.collapse.continuous
  rw [← plane_source]
  exact local_loss hg hb f hf (plane p f) (plane_lift p f) _ _

theorem cone_loss (A : Chart U) (a : inside U) :
    edgeMin p a.val.p - M ≤ floor p (A.cone a) := by
  have he : A.cone a (Triangle.e₀₁ 0) = a.val.start :=
    (A.first a 0).trans a.val.p.source
  have h := triangle_loss hg hb (A.cone_inside a)
  rw [he] at h
  exact (sub_le_sub (edge_left p a.val.p) le_rfl).trans h

end
end WildKnot.Energy
