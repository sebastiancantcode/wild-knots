module

public import Product.MSlide
public import WildKnot.ComplementSystem
public import WildKnot.PathAvoid

@[expose] public section

/-!
# Bounded loops in the complement of the standard axis

From a point in the complement go up in a narrow vertical cylinder
missing the axis, make one turn above the knot, and return. The cylinder
can be taken so narrow that the lifted angle changes by less than half
a turn on the first path. Local nonseparation supplies the path without
any local flatness assumption on the knot.
-/

namespace WildKnot.Multiplicity
open PathBar Energy Topology Set unitInterval Chains.AngularChange
noncomputable section

variable {X : Type} [TopologicalSpace X] (p : C(X,Target)) {x y : X}

theorem short_lift (a : Path x y) (ha : ∀ t, dist (p (a t)).1 (p x).1 < 1/2) (t : I) :
    height (p x) - 1/2 ≤ lift p a t := by
  let g := (ContinuousMap.fst.comp p).comp a.toContinuousMap
  obtain ⟨q,hq,hb⟩ := Chains.AngularChange.real_lift g (p x).1 ha
  let k := (lift p a).toContinuousMap - q
  have hk (z) : (k z : Angle) = 0 := by
    change ((lift p a z - q z : ℝ) : Angle) = 0
    rw [AddCircle.coe_sub,lifts,hq]
    exact sub_self _
  obtain ⟨_,he⟩ := period_exists k hk
  have h' := (he t).trans (he 0).symm
  change lift p a t - q t = lift p a 0 - q 0 at h'
  rw [Path.source] at h'
  have h₀ : q 0 = AngularAxis.representative (p x).1 := by
    have hu := hb 0
    change |q 0 - _| = dist (p (a 0)).1 (p x).1 at hu
    rw [Path.source,dist_self,abs_eq_zero,sub_eq_zero] at hu
    exact hu
  have hh := (abs_lt.mp ((hb t).trans_lt (ha t))).1
  linarith

theorem based_loop (a : Path x y) (ha : ∀ t, dist (p (a t)).1 (p x).1 < 1/2)
    (b : Path y y) (hb : ∀ t : I, (p (b t)).1 = (p y).1 + (t.val : Angle)) :
    ∃ e : Path x x, 0 < turns (e.map p.continuous) ∧ height (p x) - 1/2 ≤ edgeMin p e := by
  let u := lift p a
  let v : Path (edgeEnd p a) (edgeEnd p a + 1) :=
    ⟨⟨fun t => edgeEnd p a + t.val,by fun_prop⟩,by simp,by simp⟩
  let w : Path (edgeEnd p a + 1) (height (p x)+1) :=
    ⟨⟨fun t => u.symm t + 1,by fun_prop⟩,by simp [u],by simp [u]⟩
  let f := ContinuousMap.fst.comp p
  have hv (t : I) : (v t : Angle) = f (b t) := by
    have h₁ := lifts p a 1
    rw [Path.target,Path.target] at h₁
    change ((edgeEnd p a + t.val : ℝ) : Angle) = (p (b t)).1
    rw [AddCircle.coe_add,h₁,hb]
  have hw (t : I) : (w t : Angle) = f (a.symm t) := by
    change ((lift p a (unitInterval.symm t) + 1 : ℝ) : Angle) = (p (a (unitInterval.symm t))).1
    rw [AddCircle.coe_add,lifts,AddCircle.coe_period,add_zero]
  let e := (a.trans b).trans a.symm
  let z := (u.trans v).trans w
  have hz (t) : (z t : Angle) = (p (e t)).1 :=
    concat_lift f (p := a.trans b) (q := a.symm) (a := u.trans v) (d := w)
      (concat_lift f (p := a) (q := b) (a := u) (d := v) (lifts p a) hv) hw t
  have hl (t) : lift p e t = z t := by
    have hh := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp
      ((lift p e).continuous.sub z.continuous)
      (fun i j => by
        change ((lift p e i - z i : ℝ) : Angle) = ((lift p e j - z j : ℝ) : Angle)
        rw [AddCircle.coe_sub,AddCircle.coe_sub,lifts,lifts,hz,hz,sub_self,sub_self]) t 0
    change lift p e t - z t = lift p e 0 - z 0 at hh
    rw [Path.source,Path.source,sub_self] at hh
    exact sub_eq_zero.mp hh
  refine ⟨e,?_,?_⟩
  · have ht := hl 1
    rw [Path.target,Path.target,edgeEnd_eq] at ht
    apply (Int.cast_lt (R := ℝ)).mp
    rw [Int.cast_zero,add_left_cancel ht]
    exact one_pos
  · have hu (t) : height (p x) - 1/2 ≤ u t := short_lift p a ha t
    have hv' (t : I) : height (p x) - 1/2 ≤ v t := by
      have h := hu 1
      rw [Path.target] at h
      exact h.trans (le_add_of_nonneg_right t.property.1)
    have hw' (t : I) : height (p x) - 1/2 ≤ w t :=
      (hu (unitInterval.symm t)).trans (le_add_of_nonneg_right zero_le_one)
    obtain ⟨t,ht⟩ := min_attained (lift p e).toContinuousMap
    change edgeMin p e = lift p e t at ht
    rw [ht,hl]
    unfold z
    rw [Path.trans_apply]
    split
    · rw [Path.trans_apply]
      split
      · exact hu _
      · exact hv' _
    · exact hw' _

end
end WildKnot.Multiplicity
