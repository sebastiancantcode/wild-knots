module

public import WildKnot.FramingPeripheral

@[expose] public section

/-!
# Framing in the core complement of a parametrized tube

The peripheral homomorphism here is induced by the actual boundary map into
the complement, with the image of the core removed. The integral character
can be prescribed on that complement, and the conclusion applies to every
loop on the peripheral torus.
-/

namespace WildKnot

open Topology Set Standard
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem Standard.push_commute {x : X} {y : Y} {z : Z}
    {f : C(X,Y)} {g : C(Y,Z)} {k : C(X,Z)}
    (hf : f x = y) (hg : g y = z) (hk : k x = z) (eq : ∀ p, g (f p) = k p) :
    (push g hg).comp (push f hf) = push k hk := by
  ext a
  obtain ⟨p,rfl⟩ := loopClass_onto a
  rw [MonoidHom.comp_apply,push_class,push_class,push_class]
  exact congrArg loopClass (Path.ext (funext fun t => eq (p t)))

namespace TubeLift.Framing

/-- The complement of the core of the given solid embedding. -/
abbrev Outside (f : C(Solid,X)) := {x : X // x ∉ range (f.comp axis)}

theorem off_axis (p : Boundary) (u : Angle) : axis u ≠ p.val := by
  intro h
  have he := p.property
  rw [← h] at he
  exact zero_ne_one ((norm_zero (E := ℂ)).symm.trans he)

variable (f : C(Solid,X)) (hf : IsEmbedding f)

def inclusion (f : C(Solid,X)) (hf : IsEmbedding f) : C(Boundary,Outside f) where
  toFun p := ⟨f p.val,by
    rintro ⟨u,hu⟩
    exact off_axis p u (hf.injective hu)⟩
  continuous_toFun := by fun_prop

def framed (n : ℤ) := (inclusion f hf).comp (onBoundary n)

theorem framed_val (n : ℤ) (p : Boundary) :
    (framed f hf n p).val = f ((θ n).change p.val) := rfl

abbrev foot := inclusion f hf mark

theorem framed_mark (n : ℤ) : framed f hf n mark = foot f hf :=
  congrArg (inclusion f hf) (fixed n)

def peripheral : Loops mark →* Loops (foot f hf) :=
  push (inclusion f hf) rfl

def after (n : ℤ) : Loops mark →* Loops (foot f hf) :=
  push (framed f hf n) (framed_mark f hf n)

theorem after_eq (n : ℤ) : after f hf n = (peripheral f hf).comp (twist n) :=
  (push_commute (fixed n) (show inclusion f hf mark = foot f hf from rfl) (framed_mark f hf n)
    (fun _ => rfl)).symm

@[simp] theorem after_meridian (n : ℤ) : after f hf n meridian = peripheral f hf meridian := by
  rw [after_eq,MonoidHom.comp_apply,twist_meridian]

@[simp] theorem after_longitude (n : ℤ) :
    after f hf n longitude = peripheral f hf longitude * peripheral f hf meridian ^ n := by
  rw [after_eq,MonoidHom.comp_apply,twist_longitude,map_mul,map_zpow]

variable (χ : Loops (foot f hf) →* Multiplicative ℤ)

/-- The integer computed by restricting the character to the boundary. -/
def correction : ℤ := number (χ.comp (peripheral f hf))

theorem preferred_iff
    (hm : (χ (peripheral f hf meridian)).toAdd = 1 ∨
      (χ (peripheral f hf meridian)).toAdd = -1) (n : ℤ) :
    (χ (after f hf n longitude)).toAdd = 0 ↔ n = correction f hf χ := by
  rw [after_eq]
  exact zero_iff (χ.comp (peripheral f hf)) hm n

/-- After the unique zero-framing adjustment, the restricted character
is just the signed winding about the core. -/
theorem preferred
    (hm : (χ (peripheral f hf meridian)).toAdd = 1 ∨
      (χ (peripheral f hf meridian)).toAdd = -1) (g : Loops mark) :
    (χ (after f hf (correction f hf χ) g)).toAdd =
      winding across g * (χ (peripheral f hf meridian)).toAdd := by
  have h := (preferred_iff f hf χ hm _).mpr rfl
  conv_lhs => rw [generators g]
  rw [map_mul,map_zpow,map_zpow,after_meridian,map_mul,map_zpow,map_zpow,
    toAdd_mul,toAdd_zpow,toAdd_zpow,h,smul_zero,zero_add,zsmul_eq_mul,Int.cast_id]

/-- The twisted boundary inside an insertion, with all radii retained. -/
theorem framed_insert (P : Tube) {r : ℕ} (hr : 0 < r) (a b : Scale) (n : ℤ) (p : Boundary) :
    (framed (P.insert r noTwist a b) (P.insert_emb hr noTwist a b) n p).val =
      P.insert r (θ n) a b p.val := rfl

end TubeLift.Framing
end
end WildKnot
