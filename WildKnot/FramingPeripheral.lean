module

public import WildKnot.Framing
public import WildKnot.RotationTorus

@[expose] public section

/-!
# The longitude of a twisted tube

All loops are based at the same point of the actual tube boundary. On the
fundamental group the twist fixes the meridian and multiplies the longitude
by the n-th power of the meridian. For any integral character taking value
one or minus one on the meridian there is a unique number of twists making
the longitude evaluate to zero.
-/

namespace WildKnot

open Standard unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

namespace Standard

/-- Postcomposition with a based map in chronological loop coordinates. -/
def push (f : C(X,Y)) (h : f x = y) : Loops x →* Loops y := by
  subst y
  exact MonoidHom.op (FundamentalGroup.map f x)

theorem push_class (f : C(X,Y)) (h : f x = y) (p : Path x x) :
    push f h (loopClass p) = loopClass ((p.map f.continuous).cast h.symm h.symm) := by
  subst y
  rfl

def windingHom (f : C(X,Angle)) (x : X) : Loops x →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (winding f g)
  map_one' := congrArg Multiplicative.ofAdd (winding_one f)
  map_mul' g h := congrArg Multiplicative.ofAdd (winding_mul f g h)

theorem winding_zpow (f : C(X,Angle)) (g : Loops x) (n : ℤ) :
    winding f (g ^ n) = n * winding f g := by
  have h := congrArg Multiplicative.toAdd (map_zpow (windingHom f x) g n)
  rw [toAdd_zpow,zsmul_eq_mul] at h
  exact h

end Standard

namespace TubeLift.Framing

/-- The marked point of the torus is fixed by every twist. -/
def mark : Boundary := parameter (0,0)

theorem fixed (n : ℤ) : onBoundary n mark = mark := by
  rw [mark,onBoundary_parameter]
  exact congrArg parameter (Prod.ext rfl (show (0:Angle) + n • (0:Angle) = 0 by simp))

def slope (i j : ℤ) : Path mark mark where
  toFun t := parameter (((i • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle))
  continuous_toFun := by fun_prop
  source' := by simp [mark]
  target' := by
    have h (n : ℤ) : ((n • (1 : ℝ) : ℝ) : Angle) = 0 := (AddCircle.coe_eq_zero_iff _).mpr ⟨n,rfl⟩
    change parameter (((i • (1:ℝ) : ℝ) : Angle), ((j • (1:ℝ) : ℝ) : Angle)) = _
    rw [h,h]
    rfl

abbrev along := Surface.first parameter.symm
abbrev across := Surface.second parameter.symm

@[simp] theorem slope_along (i j : ℤ) : winding along (loopClass (slope i j)) = i := by
  have h := winding_lift along (slope i j) ⟨fun t => i • t.val, by fun_prop⟩ (by
    intro t
    exact (congrArg Prod.fst (parameter.symm_apply_apply
      (((i • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle)))).symm)
  apply Int.cast_injective (α := ℝ)
  simpa using h

@[simp] theorem slope_across (i j : ℤ) : winding across (loopClass (slope i j)) = j := by
  have h := winding_lift across (slope i j) ⟨fun t => j • t.val, by fun_prop⟩ (by
    intro t
    exact (congrArg Prod.snd (parameter.symm_apply_apply
      (((i • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle)))).symm)
  apply Int.cast_injective (α := ℝ)
  simpa using h

def longitude : Loops mark := loopClass (slope 1 0)
def meridian : Loops mark := loopClass (slope 0 1)

theorem slope_class (i j : ℤ) :
    loopClass (slope i j) = longitude ^ i * meridian ^ j := by
  apply Surface.ext parameter.symm
  · change winding along _ = winding along _
    simp [longitude,meridian,winding_mul,winding_zpow]
  · change winding across _ = winding across _
    simp [longitude,meridian,winding_mul,winding_zpow]

theorem generators (g : Loops mark) :
    g = longitude ^ winding along g * meridian ^ winding across g := by
  rw [← slope_class]
  exact Surface.ext parameter.symm (slope_along _ _).symm (slope_across _ _).symm

/-- The induced map on the fundamental group of the boundary. -/
def twist (n : ℤ) : Loops mark →* Loops mark := push (onBoundary n) (fixed n)

theorem twist_slope (n i j : ℤ) :
    twist n (loopClass (slope i j)) = loopClass (slope i (j + n*i)) := by
  rw [twist,push_class]
  apply congrArg loopClass
  apply Path.ext
  funext t
  change onBoundary n (parameter (((i • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle))) =
    parameter (((i • t.val : ℝ) : Angle), (((j+n*i) • t.val : ℝ) : Angle))
  rw [onBoundary_parameter]
  apply congrArg parameter
  refine Prod.ext rfl ?_
  change ((j • t.val : ℝ) : Angle) + n • ((i • t.val : ℝ) : Angle) = _
  simp only [add_smul,mul_smul,AddCircle.coe_add,AddCircle.coe_zsmul]

@[simp] theorem twist_meridian (n : ℤ) : twist n meridian = meridian := by
  simp [meridian,twist_slope]

@[simp] theorem twist_longitude (n : ℤ) : twist n longitude = longitude * meridian ^ n := by
  unfold longitude
  rw [twist_slope,mul_one,zero_add,slope_class,zpow_one]
  rfl

/-- The sign of the meridian is allowed to depend on the orientation convention. -/
def number (χ : Loops mark →* Multiplicative ℤ) : ℤ :=
  -(χ longitude).toAdd * (χ meridian).toAdd

theorem longitude_value (χ : Loops mark →* Multiplicative ℤ) (n : ℤ) :
    (χ (twist n longitude)).toAdd =
      (χ longitude).toAdd + n * (χ meridian).toAdd := by
  rw [twist_longitude,map_mul,map_zpow,toAdd_mul,toAdd_zpow,zsmul_eq_mul,Int.cast_id]

theorem zero_iff (χ : Loops mark →* Multiplicative ℤ)
    (hm : (χ meridian).toAdd = 1 ∨ (χ meridian).toAdd = -1) (n : ℤ) :
    (χ (twist n longitude)).toAdd = 0 ↔ n = number χ := by
  rw [longitude_value,number]
  rcases hm with h|h <;> rw [h] <;> simp only [mul_neg,mul_one] <;> omega

theorem zero_framing (χ : Loops mark →* Multiplicative ℤ)
    (hm : (χ meridian).toAdd = 1 ∨ (χ meridian).toAdd = -1) :
    ∃! n : ℤ, (χ (twist n longitude)).toAdd = 0 :=
  ⟨number χ,(zero_iff χ hm _).mpr rfl,fun n => (zero_iff χ hm n).mp⟩

end TubeLift.Framing
end
end WildKnot
