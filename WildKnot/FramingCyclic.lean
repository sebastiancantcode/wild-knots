module

public import WildKnot.FramingComplement

@[expose] public section

/-!
# Preferred framings and cyclic lifts

On the peripheral torus the covering sends (i,j) to (r*i,j).
We use the character pulled back from the core complement downstairs.
In this convention the signed meridional value is unchanged, whereas the
uncorrected longitudinal value is multiplied by r. Thus the zero framing
lifts by multiplying its twist number by r.
-/

namespace WildKnot.TubeLift.Framing

open Standard
noncomputable section

variable (r : ℕ)

theorem cover_turn (n : ℤ) (p : Solid) :
    Lift.cover r ((θ ((r:ℤ)*n)).change p) = (θ n).change (Lift.cover r p) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (phase ((r:ℤ)*n) p.1).val * p.2.val = (phase n (r • p.1)).val * p.2.val
  rw [phase,phase,mul_comm (r:ℤ),mul_smul,natCast_zsmul]

/-- Covering of the parameter torus restricted to the boundary. -/
def boundaryCover : C(Boundary,Boundary) where
  toFun p := ⟨Lift.cover r p.val,p.property⟩
  continuous_toFun := by unfold Lift.cover; fun_prop

theorem boundaryCover_mark : boundaryCover r mark = mark :=
  Subtype.ext (Prod.ext (show r • (0:Angle) = 0 from smul_zero _) rfl)

theorem boundaryCover_parameter (p : Angle × Angle) :
    boundaryCover r (parameter p) = parameter (r • p.1,p.2) := rfl

def project : Loops mark →* Loops mark := push (boundaryCover r) (boundaryCover_mark r)

theorem project_slope (i j : ℤ) :
    project r (loopClass (slope i j)) = loopClass (slope ((r:ℤ)*i) j) := by
  rw [project,push_class]
  apply congrArg loopClass
  apply Path.ext
  funext t
  change boundaryCover r (parameter (((i • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle))) =
    parameter (((((r:ℤ)*i) • t.val : ℝ) : Angle), ((j • t.val : ℝ) : Angle))
  rw [boundaryCover_parameter,mul_smul,natCast_zsmul,AddCircle.coe_nsmul]

@[simp] theorem project_meridian : project r meridian = meridian := by
  simp [meridian,project_slope]

@[simp] theorem project_longitude : project r longitude = longitude ^ r := by
  unfold longitude
  rw [project_slope,mul_one,slope_class,zpow_zero,mul_one,zpow_natCast]
  rfl

variable (P : Tube) {r : ℕ} (hr : 0 < r)

theorem cover_off {p : Solid} (hp : p ∉ Set.range ((P.lift r).comp axis)) (hr : 0 < r) :
    Lift.cover r p ∉ Set.range (P.original.comp axis) := by
  rintro ⟨u,hu⟩
  have he : Lift.cover r p ∈ Set.range P.original := ⟨axis u,hu⟩
  have hq : p ∈ Set.range (P.lift r) := by rw [P.full_preimage hr]; exact he
  obtain ⟨q,rfl⟩ := hq
  have hc : P.original (axis u) = P.original (Lift.cover r q) := hu.trans (P.projects hr q)
  have hz : center = q.2 := congrArg Prod.snd (P.emb.injective hc)
  exact hp ⟨q.1,congrArg (P.lift r) (show axis q.1 = q from Prod.ext rfl hz)⟩

/-- Restriction of the actual covering map to core complements. -/
def down (hr : 0 < r) : C(Outside (P.lift r),Outside P.original) where
  toFun p := ⟨Lift.cover r p.val,cover_off P p.property hr⟩
  continuous_toFun := by unfold Lift.cover; fun_prop

theorem down_foot (hr : 0 < r) :
    down P hr (foot (P.lift r) (P.embeds hr)) = foot P.original P.emb := by
  apply Subtype.ext
  change Lift.cover r (P.lift r mark.val) = P.original mark.val
  rw [P.projects hr]
  exact congrArg P.original (congrArg Subtype.val (boundaryCover_mark r))

def projectLoops (hr : 0 < r) :
    Loops (foot (P.lift r) (P.embeds hr)) →* Loops (foot P.original P.emb) :=
  push (down P hr) (down_foot P hr)

theorem down_peripheral (hr : 0 < r) (g : Loops mark) :
    projectLoops P hr (peripheral (P.lift r) (P.embeds hr) g) =
      peripheral P.original P.emb (project r g) := by
  obtain ⟨p,rfl⟩ := loopClass_onto g
  simp only [projectLoops,peripheral,project,push_class]
  apply congrArg loopClass
  apply Path.ext
  funext t
  exact Subtype.ext (P.projects hr (p t).val)

theorem down_after (hr : 0 < r) (n : ℤ) (g : Loops mark) :
    projectLoops P hr (after (P.lift r) (P.embeds hr) ((r:ℤ)*n) g) =
      after P.original P.emb n (project r g) := by
  obtain ⟨p,rfl⟩ := loopClass_onto g
  simp only [projectLoops,after,project,push_class]
  apply congrArg loopClass
  apply Path.ext
  funext t
  apply Subtype.ext
  exact (P.projects hr _).trans (congrArg P.original (cover_turn r n (p t).val))

abbrev Character (P : Tube) := Loops (foot P.original P.emb) →* Multiplicative ℤ

variable (χ : Character P)

/-- The signed character on the lifted core complement is pulled back. -/
def pull (hr : 0 < r) :
    Loops (foot (P.lift r) (P.embeds hr)) →* Multiplicative ℤ :=
  χ.comp (projectLoops P hr)

@[simp] theorem pull_meridian (hr : 0 < r) :
    pull P χ hr (peripheral (P.lift r) (P.embeds hr) meridian) =
      χ (peripheral P.original P.emb meridian) := by
  rw [pull,MonoidHom.comp_apply,down_peripheral,project_meridian]

@[simp] theorem pull_longitude (hr : 0 < r) :
    (pull P χ hr (peripheral (P.lift r) (P.embeds hr) longitude)).toAdd =
      (r:ℤ) * (χ (peripheral P.original P.emb longitude)).toAdd := by
  rw [pull,MonoidHom.comp_apply,down_peripheral,project_longitude,map_pow,map_pow,toAdd_pow,
    nsmul_eq_mul]

theorem correction_pull (hr : 0 < r) :
    correction (P.lift r) (P.embeds hr) (pull P χ hr) =
      (r:ℤ) * correction P.original P.emb χ := by
  simp only [correction,number,MonoidHom.comp_apply,pull_meridian,pull_longitude]
  ring

/-- A single framing sequence in the sense used by TubeLift.placement. -/
def sequence (r : ℕ) : Framing := θ ((r:ℤ) * correction P.original P.emb χ)

theorem sequence_projects (r : ℕ) (p : Solid) :
    Lift.cover r ((sequence P χ r).change p) = (θ (correction P.original P.emb χ)).change
      (Lift.cover r p) := cover_turn _ _ _

/-- One correction downstairs normalizes the entire tower, including
negative meridian convention. -/
theorem sequence_preferred (hr : 0 < r)
    (hm : (χ (peripheral P.original P.emb meridian)).toAdd = 1 ∨
      (χ (peripheral P.original P.emb meridian)).toAdd = -1) (g : Loops mark) :
    (pull P χ hr (after (P.lift r) (P.embeds hr)
      ((r:ℤ) * correction P.original P.emb χ) g)).toAdd =
        winding across g * (χ (peripheral P.original P.emb meridian)).toAdd := by
  rw [← correction_pull P χ hr,preferred, pull_meridian]
  simpa only [pull_meridian] using hm

end
end WildKnot.TubeLift.Framing
