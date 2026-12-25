module

public import WildKnot.ClaspCoordinates
public import WildKnot.TubeLiftPatternRoutes

@[expose] public section

/-!
# Points away from the walls in the clasp complement

The rectangular diagram is concentrated on five vertical and five
horizontal coordinate lines, at heights between minus five and five.
Above it, only the seam needs to be avoided.
-/

namespace WildKnot.Clasp.Wall
open Topology Set Filter unitInterval Miter Standard TubeLift Diagram
noncomputable section

def clear (p : Complement) : Prop :=
  X p ≠ 0 ∧ (5 < Z p ∨
    (X p ≠ 20 ∧ X p ≠ 30 ∧ X p ≠ 40 ∧ X p ≠ 60 ∧ X p ≠ 70 ∧
      Y p ≠ -20 ∧ Y p ≠ -10 ∧ Y p ≠ 0 ∧ Y p ≠ 10 ∧ Y p ≠ 20))

def awayX (x : ℝ) : Prop := x ≠ 20 ∧ x ≠ 30 ∧ x ≠ 40 ∧ x ≠ 60 ∧ x ≠ 70
def awayY (y : ℝ) : Prop := y ≠ -20 ∧ y ≠ -10 ∧ y ≠ 0 ∧ y ≠ 10 ∧ y ≠ 20

def free (x y z : ℝ) : Prop :=
  0 < x ∧ x < 100 ∧ (5 < z ∨ awayX x ∧ awayY y)

theorem clear_iff (p : Complement) : clear p ↔ free (X p) (Y p) (Z p) := by
  have hx : X p ≠ 0 ↔ 0 < X p := ⟨fun hn => lt_of_le_of_ne (X_bound p).1 hn.symm,ne_of_gt⟩
  simp only [clear,free,hx,(X_bound p).2,true_and,awayX,awayY,and_assoc]

def plane (y z : ℝ) : ℂ := (y / 50 : ℝ) + (z / 50 : ℝ) * Complex.I

@[simp] theorem plane_re (y z : ℝ) : (plane y z).re = y / 50 := by simp [plane]
@[simp] theorem plane_im (y z : ℝ) : (plane y z).im = z / 50 := by simp [plane]

def ambient (x y z : ℝ) : Angle × ℂ :=
  ((((x+50)/100 : ℝ) : Angle), plane y z)

def into (p : Solid) : Angle × ℂ := (p.1,p.2.val)

theorem point_eq (p : Complement) : ambient (X p) (Y p) (Z p) = into p.val := by
  refine Prod.ext (X_eq p) (Complex.ext ?_ ?_) <;> simp [ambient,into,Y,Z]

def good (x y z : ℝ) : Prop :=
  plane y z ∈ Metric.closedBall (0:ℂ) 1 ∧ ambient x y z ∉ range (into ∘ core)

theorem good_self (p : Complement) : good (X p) (Y p) (Z p) := by
  constructor
  · rw [show plane (Y p) (Z p) = p.val.2.val from congrArg Prod.snd (point_eq p)]
    exact p.val.2.property
  · rw [point_eq]
    rintro ⟨t,h⟩
    exact p.property ⟨t,Prod.ext (congrArg (Prod.fst : Angle × ℂ → Angle) h) (Subtype.ext (congrArg Prod.snd h))⟩

def here (x y z : ℝ) (h : good x y z) : Complement :=
  ⟨((((x+50)/100 : ℝ) : Angle),⟨plane y z,h.1⟩),by
    rintro ⟨u,hu⟩
    exact h.2 ⟨u,congrArg into hu⟩⟩

theorem here_X {x y z : ℝ} (h : good x y z) (hx : 0 ≤ x) (hx' : x < 100) :
    X (here x y z h) = x := X_solve _ hx hx' rfl

@[simp] theorem here_Y {x y z : ℝ} (h : good x y z) : Y (here x y z h) = y := by
  simp [here,Y]; ring

@[simp] theorem here_Z {x y z : ℝ} (h : good x y z) : Z (here x y z h) = z := by
  simp [here,Z]; ring

@[simp] theorem here_self (p : Complement) : here (X p) (Y p) (Z p) (good_self p) = p :=
  Subtype.ext (Prod.ext (X_eq p) (Subtype.ext (congrArg Prod.snd (point_eq p))))

theorem here_cont {T : Type*} [TopologicalSpace T] {x y z : T → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z)
    (h : ∀ t, good (x t) (y t) (z t)) :
    Continuous (fun t => here (x t) (y t) (z t) (h t)) := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (AddCircle.continuous_mk' _).comp ((hx.add continuous_const).div_const _)
  · apply Continuous.subtype_mk
    unfold plane
    fun_prop

end
end WildKnot.Clasp.Wall
