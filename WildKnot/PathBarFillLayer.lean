module

public import WildKnot.PathBarFill
public import WildKnot.PathBarAmbient

@[expose] public section

/-!
# Free homotopy through a filled child tube

A loop in a layer can be deformed in the parent tube to the loop with the
same angular coordinate and fixed transverse coordinate on the outer band.
For weights vanishing on the inner band, the preceding gluing theorem
therefore gives an explicit formula on all loops in terms of the outer band.
-/

namespace WildKnot
open Topology Set unitInterval PathBar TubeLift TubeLift.Collar TubeLift.Framing
noncomputable section

namespace PathBar.Weight
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (W : Weight X)

def atPoint (x : X) : Loops x →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (W.val (rep g))
  map_one' := by
    have e : (rep (1 : Loops x)).Homotopic (Path.refl x) := by
      rw [← Path.Homotopic.Quotient.eq,mk_rep,Path.Homotopic.Quotient.mk_refl]
      rfl
    rw [W.congr e,W.refl_val]
    rfl
  map_mul' g h := by rw [← W.congr (rep_mul g h),W.trans]; rfl

theorem atPoint_loop {x : X} (p : Path x x) :
    (W.atPoint x (Standard.loopClass p)).toAdd = W.val p := by
  apply W.congr
  rw [← Path.Homotopic.Quotient.eq,mk_rep]
  rfl

theorem based {x y : X} (a : Path x y) (p : Path y y) :
    W.val ((a.trans p).trans a.symm) = W.val p := by
  rw [W.trans,W.trans,W.symm_val]
  abel

theorem boundary_formula (A : Weight Boundary) {x : Boundary} (p : Path x x) :
    A.val p = Standard.winding along (Standard.loopClass p) * A.val (slope 1 0) +
      Standard.winding across (Standard.loopClass p) * A.val (slope 0 1) := by
  let : PathConnectedSpace Boundary := parameter.pathConnectedSpace
  let R := routes mark
  let u := R.go x
  have e : R.close p = Standard.loopClass ((u.trans p).trans u.symm) := by
    unfold Standard.loopClass
    rw [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm]
    rfl
  have he : (A.atPoint mark (R.close p)).toAdd = A.val p := by
    rw [e,A.atPoint_loop,A.based]
  rw [← he,generators (R.close p),map_mul,map_zpow,map_zpow,
    toAdd_mul,toAdd_zpow,toAdd_zpow,
    Framing.longitude,Framing.meridian,A.atPoint_loop,A.atPoint_loop,
    winding_close,winding_close,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id]

theorem boundary_zero (A : Weight Boundary)
    (h₁ : A.val (slope 1 0) = 0) (h₂ : A.val (slope 0 1) = 0) : A.Vanishes := by
  intro x p
  rw [A.boundary_formula,h₁,h₂,mul_zero,mul_zero,zero_add]

theorem band_zero (s : Stage) (A : Weight (band s))
    (h : (A.pull (sectionMid s)).Vanishes) : A.Vanishes := by
  intro x p
  have e := A.homotopy (bandDeformation s).toHomotopy p
  exact e.trans (h _ (p.map (orient s).continuous))

end PathBar.Weight

namespace Clasp.Layer
open Cyclic

variable {s t : Stage} (h : Tucked s t)

def coord (s t : Stage) : C(↥(openLayer s t),Angle) :=
  ⟨fun x => (unpack s open_in x).1,(unpack s open_in).continuous.fst⟩

def outerPoint (s t : Stage) : C(↥(openLayer s t),Boundary) :=
  ⟨fun x => parameter (coord s t x,0),
    parameter.continuous.comp ((coord s t).continuous.prodMk continuous_const)⟩

def outward (h : Tucked s t) : C(↥(openLayer s t),↥(openLayer s t)) :=
  (fromParent h).comp ((sectionMid s).comp (outerPoint s t))

theorem open_bound (x : openLayer s t) : ‖(unpack s open_in x).2.val‖ < 1 := by
  rw [← in_chart,chart_unpack]
  exact x.property.1

def interpolate (s t : Stage) (p : I × ↥(openLayer s t)) : ℂ :=
  (1-p.1.val) • (unpack s open_in p.2).2.val + p.1.val • (middle (outerPoint s t p.2)).2.val

theorem interpolate_bound (p : I × ↥(openLayer s t)) : ‖interpolate s t p‖ < 1 := by
  have ha := open_bound p.2
  have hb : ‖(middle (outerPoint s t p.2)).2.val‖ < 1 := by rw [norm_middle]; norm_num
  rw [← dist_zero_right,← Metric.mem_ball] at ha hb ⊢
  exact (convex_ball (0:ℂ) (1:ℝ)) ha hb (sub_nonneg.mpr p.1.property.2)
    p.1.property.1 (sub_add_cancel _ _)

def shift (s t : Stage) : C(I × ↥(openLayer s t),Solid) where
  toFun p := (coord s t p.2,⟨interpolate s t p,Metric.mem_closedBall.mpr
    (by rw [dist_zero_right]; exact (interpolate_bound p).le)⟩)
  continuous_toFun := by unfold interpolate; fun_prop

theorem shift_zero (x : openLayer s t) : s.chart (shift s t (0,x)) = x.val := by
  have e : shift s t (0,x) = unpack s open_in x := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change interpolate _ _ _ = _
    simp [interpolate]
  rw [e,chart_unpack]

theorem shift_one (x : openLayer s t) :
    s.chart (shift s t (1,x)) = (outward h x).val := by
  have e : shift s t (1,x) = middle (outerPoint s t x) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change interpolate _ _ _ = _
    simp [interpolate]
  rw [e]
  rfl

theorem shift_val (A : Weight (openLayer s t)) (hc : (A.pull (fromChild h)).Vanishes)
    {x : openLayer s t} (p : Path x x) : A.val p = A.val (p.map (outward h).continuous) := by
  have hz : (A.pull (Weight.overlap (openLayer s t) (interior (range t.chart)))).Vanishes := by
    let f := (Homeomorph.setCongr h.overlap).toContinuousMap
    exact fun _ q => hc _ (q.map f.continuous)
  let F : C(I × I,ℂ × ℝ) := ⟨fun z => s.chart (shift s t (z.1,p z.2)),by fun_prop⟩
  apply A.free_homotopy (open_layer s t) isOpen_interior hz _ _ F
  · exact fun _ => shift_zero _
  · exact fun _ => shift_one h _
  · intro u
    change s.chart (shift s t (u,p 0)) = s.chart (shift s t (u,p 1))
    rw [p.source,p.target]
  · intro z
    rw [h.cover]
    exact (in_chart s _).mpr (interpolate_bound (z.1,p z.2))

end Clasp.Layer
end
end WildKnot
