module

public import WildKnot.TubeLift

@[expose] public section

/-!
# Integral twists of a solid torus

Rotate a disk fiber through n times its base angle. The resulting
homeomorphism fixes the core pointwise and acts on the boundary as
the shear (u,v) ↦ (u,v + n • u), in turns.
-/

namespace WildKnot.TubeLift.Framing
open Standard
noncomputable section

/-- The unit complex multiplier of the twist at the given base angle. -/
def phase (n : ℤ) (u : Angle) : Circle := AddCircle.toCircle (n • u)

theorem phase_continuous (n : ℤ) : Continuous (phase n) :=
  AddCircle.continuous_toCircle.comp (continuous_zsmul n)

def turn (n : ℤ) : C(Solid,Solid) where
  toFun p := (p.1,⟨(phase n p.1).val * p.2.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,Circle.norm_coe,one_mul]
    exact norm_le p.2⟩)
  continuous_toFun := by have := phase_continuous n; fun_prop

@[simp] theorem turn_zero (p : Solid) : turn 0 p = p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (phase 0 p.1).val * p.2.val = p.2.val
  simp [phase]

@[simp] theorem turn_add (m n : ℤ) (p : Solid) :
    turn m (turn n p) = turn (m + n) p := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (phase m p.1).val * ((phase n p.1).val * p.2.val) = (phase (m+n) p.1).val * p.2.val
  rw [← mul_assoc]
  simp only [phase,add_smul,AddCircle.toCircle_add,Circle.coe_mul]

/-- The framing which makes n full positive turns along a longitude. -/
def θ (n : ℤ) : Framing where
  change := {
    toFun := turn n
    invFun := turn (-n)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    continuous_toFun := (turn n).continuous
    continuous_invFun := (turn (-n)).continuous }
  first _ := rfl
  core u := by
    refine Prod.ext rfl (Subtype.ext ?_)
    exact mul_zero _

theorem norm_change (n : ℤ) (p : Solid) : ‖((θ n).change p).2.val‖ = ‖p.2.val‖ := by
  change ‖(phase n p.1).val * p.2.val‖ = _
  rw [norm_mul,Circle.norm_coe,one_mul]

/-- The same twist works at every choice of radius. -/
theorem scale_change (a : Scale) (n : ℤ) (p : Solid) :
    a.map ((θ n).change p) = (θ n).change (a.map p) := by
  obtain ⟨s,_,_,h⟩ := a.radial
  refine Prod.ext rfl (Subtype.ext ?_)
  change (a.g ((θ n).change p).2).val = (phase n p.1).val * (a.g p.2).val
  rw [h,h,mul_smul_comm]
  rfl

abbrev Boundary := {p : Solid // ‖p.2.val‖ = 1}

def toDisk (u : Angle) : Disk :=
  ⟨(Placement.param.symm u).val,by simp [Metric.mem_closedBall]⟩

def fiber (p : Boundary) : Circle :=
  ⟨p.val.2.val,by exact Metric.mem_sphere.mpr ((dist_zero_right _).trans p.property)⟩

/-- Genuine product coordinates on the boundary of the model solid torus. -/
def parameter : Angle × Angle ≃ₜ Boundary where
  toFun p := ⟨(p.1,toDisk p.2),Circle.norm_coe _⟩
  invFun p := (p.val.1,Placement.param (fiber p))
  left_inv p := Prod.ext rfl (Placement.param.apply_symm_apply _)
  right_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext
    (congrArg (fun z : Circle => z.val) (Placement.param.symm_apply_apply (fiber p)))))
  continuous_toFun := by unfold toDisk; fun_prop
  continuous_invFun := by have := Placement.param.continuous; unfold fiber; fun_prop

def shear (n : ℤ) : C(Angle × Angle, Angle × Angle) where
  toFun p := (p.1,p.2 + n • p.1)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.add (continuous_fst.zsmul n))

theorem change_parameter (n : ℤ) (p : Angle × Angle) :
    (θ n).change (parameter p).val = (parameter (shear n p)).val := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change (AddCircle.toCircle (n • p.1)).val * (Placement.param.symm p.2).val =
    (Placement.param.symm (p.2 + n • p.1)).val
  have h (u : Angle) : Placement.param.symm u = u.toCircle :=
    AddCircle.homeomorphCircle_apply _ _
  rw [h,h,AddCircle.toCircle_add,Circle.coe_mul,mul_comm]

/-- The restriction of the solid twist to its invariant boundary. -/
def onBoundary (n : ℤ) : C(Boundary,Boundary) where
  toFun p := ⟨(θ n).change p.val,(norm_change _ _).trans p.property⟩
  continuous_toFun := by fun_prop

theorem onBoundary_parameter (n : ℤ) (p : Angle × Angle) :
    onBoundary n (parameter p) = parameter (shear n p) :=
  Subtype.ext (change_parameter n p)

/-- The same peripheral shear holds after insertion into any parent. -/
theorem insert_parameter (P : Tube) (a b : Scale) (r : ℕ) (n : ℤ) (p : Angle × Angle) :
    P.insert r (θ n) a b (parameter p).val =
      P.insert r noTwist a b (parameter (shear n p)).val := by
  change b.map (P.lift r (a.map ((θ n).change (parameter p).val))) = _
  rw [change_parameter]
  rfl

end
end WildKnot.TubeLift.Framing
