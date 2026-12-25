module

public import WildKnot.ComplementSystem
public import WildKnot.SingularGauge

@[expose] public section

/-!
# The completed complement with real corrections in both angles

A bounded correction in the first angle controls the filtration.
The second correction only has to be continuous, since every loop
has unchanged meridional winding.
-/

namespace WildKnot.Energy
open Set
noncomputable section

variable (q : AngularAxis) (g : C(ℂ × ℝ,ℝ)) (L : Curves) (u : C(↥((range L)ᶜ),ℝ))

def meridianCorrection : C(↥(domain L q),ℝ) :=
  u.comp ⟨fun x => ⟨x.val,x.property.2⟩,continuous_subtypeVal.subtype_mk _⟩

def corrected : C(↥(domain L q),Target) :=
  ⟨fun x => (q.angle x.val + (g x.val : Angle),
    Berry.angle (L,x.val) + (u ⟨x.val,x.property.2⟩ : Angle)),
    ((axis L q).continuous.add ((AddCircle.continuous_mk' _).comp
      (g.continuous.comp continuous_subtypeVal))).prodMk
      ((berry L q).continuous.add ((AddCircle.continuous_mk' _).comp
        (meridianCorrection q L u).continuous))⟩

theorem corrected_apply (x : ↥(domain L q)) :
    corrected q g L u x = (q.angle x.val + (g x.val : Angle),
      Berry.angle (L,x.val) + (u ⟨x.val,x.property.2⟩ : Angle)) := rfl

variable (B : ℝ) (hb : ∀ x, ‖g x‖ ≤ B)

def correctedChange : PhaseChange (corrected q g L u) (phases L q) where
  g := g.comp ⟨Subtype.val,continuous_subtypeVal⟩
  B := B
  bound x := hb x.val
  congr _ := rfl
  winding _ a := Standard.winding_corrected
    (f := ContinuousMap.snd.comp (phases L q))
    (g := ContinuousMap.snd.comp (corrected q g L u))
    (meridianCorrection q L u) (fun _ => rfl) (Standard.loopClass a)

def correctedEquiv (r : ℕ) :
    (cells (corrected q g L u) r).all.H₁ ≃ₗ[Coeff] (system L q r).H₁ :=
  (correctedChange q g L u B hb).equiv r

end
end WildKnot.Energy
