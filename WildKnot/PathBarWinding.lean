module

public import WildKnot.PathBarClaspCharacter
public import WildKnot.PathBarCoefficients
public import WildKnot.LoopCharacter

@[expose] public section

/-!
# Moving a knot off a test space

A circle-valued map on the universal complement assigns a phase to a
curve and a point off that curve. Along a homotopy of curves disjoint
from a fixed test space, the two resulting phases differ by a continuous
real gauge on the entire test space. Thus the induced winding numbers
and rank-one transports agree on all loops there.

The character is pulled back from the two-torus. This avoids imposing
any local or global path connectivity hypothesis on the test space.
-/

namespace WildKnot
open Topology Set unitInterval
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

namespace Standard

theorem winding_comp (f : C(Y,Angle)) (u : C(X,Y)) (p : Path x x) :
    winding (f.comp u) (loopClass p) =
      winding f (loopClass (p.map u.continuous)) := rfl

variable {f g : C(X,Angle)}

/-- Adding a single-valued real function on the test space does not
change the integral winding number of any closed path. -/
theorem winding_corrected (h : C(X,ℝ)) (e : ∀ y, g y = f y + (h y : Angle))
    (a : Loops x) : winding g a = winding f a := by
  obtain ⟨p,rfl⟩ := loopClass_onto a
  obtain ⟨v,d,hd⟩ := PathBar.real_lift f p (Clasp.Cyclic.coe_realRep _)
  let F : C(I,ℝ) := ⟨fun t => d t + h (p t),by fun_prop⟩
  have hF (t) : (F t : Angle) = g (p t) := by
    change ((d t + h (p t) : ℝ) : Angle) = _
    rw [AddCircle.coe_add,hd,e]
  apply Int.cast_injective (α := ℝ)
  rw [winding_lift _ _ F hF,winding_lift _ _ d.toContinuousMap hd]
  change d 1 + h (p 1) - (d 0 + h (p 0)) = d 1 - d 0
  rw [p.target,p.source,add_sub_add_right_eq_sub]

/-- Lift the difference along the whole homotopy, starting at zero. -/
theorem homotopy_correction (H : f.Homotopy g) :
    ∃ h : C(X,ℝ), ∀ y, g y = f y + (h y : Angle) := by
  let D : C(I × X,Angle) := ⟨fun p => H p - f p.2, by fun_prop⟩
  let c := AddCircle.isCoveringMap_coe (1 : ℝ)
  have h₀ (y : X) : D (0,y) = ((0 : C(X,ℝ)) y : Angle) := by
    change H (0,y) - f y = ((0 : ℝ) : Angle)
    rw [H.apply_zero,sub_self,AddCircle.coe_zero]
  let L := c.liftHomotopy D 0 h₀
  refine ⟨⟨fun y => L (1,y),L.continuous.comp (continuous_const.prodMk continuous_id)⟩,
    fun y => ?_⟩
  have e : (L (1,y) : Angle) = H (1,y) - f y := congrFun (c.liftHomotopy_lifts D 0 h₀) (1,y)
  change g y = f y + (L (1,y) : Angle)
  rw [e,H.apply_one,add_sub_cancel]

theorem winding_homotopy (H : f.Homotopy g) (a : Loops x) : winding f a = winding g a := by
  obtain ⟨h,e⟩ := homotopy_correction H
  exact (winding_corrected h e a).symm

theorem winding_add (f g : C(X,Angle)) (a : Loops x) :
    winding (f + g) a = winding f a + winding g a := by
  obtain ⟨p,rfl⟩ := loopClass_onto a
  obtain ⟨_,d,hd⟩ := PathBar.real_lift f p (Clasp.Cyclic.coe_realRep _)
  obtain ⟨_,e,he⟩ := PathBar.real_lift g p (Clasp.Cyclic.coe_realRep _)
  let F : C(I,ℝ) := d.toContinuousMap + e.toContinuousMap
  have hF (t) : (F t : Angle) = (f + g) (p t) := by
    change ((d t + e t : ℝ) : Angle) = _
    rw [AddCircle.coe_add,hd,he,ContinuousMap.add_apply]
  apply Int.cast_injective (α := ℝ)
  rw [winding_lift _ _ F hF,Int.cast_add,winding_lift _ _ d.toContinuousMap hd,
    winding_lift _ _ e.toContinuousMap he]
  change d 1 + e 1 - (d 0 + e 0) = d 1 - d 0 + (e 1 - e 0)
  abel

theorem winding_neg (f : C(X,Angle)) (a : Loops x) :
    winding (-f) a = - winding f a := by
  obtain ⟨p,rfl⟩ := loopClass_onto a
  obtain ⟨_,d,hd⟩ := PathBar.real_lift f p (Clasp.Cyclic.coe_realRep _)
  have hF (t) : ((-d.toContinuousMap) t : Angle) = (-f) (p t) := by
    change ((-d t : ℝ) : Angle) = _
    rw [AddCircle.coe_neg,hd,ContinuousMap.neg_apply]
  apply Int.cast_injective (α := ℝ)
  rw [winding_lift _ _ _ hF,Int.cast_neg,winding_lift _ _ d.toContinuousMap hd]
  change -d 1 - -d 0 = -(d 1 - d 0)
  abel

end Standard

namespace Berry

variable (F : C({q : Pairs // free q}, Angle)) (K : Curves)
    (u : C(X,ℂ × ℝ)) (h : ∀ y, u y ∉ range K)

/-- Restrict a universal phase to one curve and an arbitrary family of
points outside that curve. -/
def evaluate : C(X,Angle) :=
  ⟨fun y => F ⟨(K,u y),h y⟩,
    F.continuous.comp ((continuous_const.prodMk u.continuous).subtype_mk _)⟩

variable {K} {L : Curves} {u} {h} {k : ∀ y, u y ∉ range L}

/-- Joint continuity of the universal phase converts a deformation
of the curve avoiding the test space into a homotopy of phases. -/
def evaluateHom (H : K.Homotopy L)
    (avoid : ∀ t y, u y ∉ range (fun z => H (t,z))) :
    (evaluate F K u h).Homotopy (evaluate F L u k) where
  toFun p := F ⟨(H.toContinuousMap.curry p.1,u p.2),avoid p.1 p.2⟩
  continuous_toFun := F.continuous.comp
    (((H.toContinuousMap.curry.continuous.comp continuous_fst).prodMk
      (u.continuous.comp continuous_snd)).subtype_mk _)
  map_zero_left _ := congrArg F (Subtype.ext
    (Prod.ext (ContinuousMap.ext fun z => H.apply_zero z) rfl))
  map_one_left _ := congrArg F (Subtype.ext
    (Prod.ext (ContinuousMap.ext fun z => H.apply_one z) rfl))

theorem winding_evaluate (H : K.Homotopy L)
    (avoid : ∀ t y, u y ∉ range (fun z => H (t,z))) (a : Standard.Loops x) :
    Standard.winding (evaluate F K u h) a = Standard.winding (evaluate F L u k) a :=
  Standard.winding_homotopy (evaluateHom F H avoid) a

/-- Pull the actual Berry phase back to a test space disjoint from the curve. -/
abbrev phaseOn (K : Curves) (u : C(X,ℂ × ℝ)) (h : ∀ y, u y ∉ range K) : C(X,Angle) :=
  evaluate character K u h

theorem phaseOn_eq : phaseOn K u h = (onComplement K).comp ⟨fun y => ⟨u y,h y⟩,u.continuous.subtype_mk _⟩ := rfl

/-- Invariance on the complement of a whole deformation region. -/
theorem move_correction {U : Set (ℂ × ℝ)}
    (H : K.HomotopicWith L (fun M => range M ⊆ U)) (avoid : ∀ y, u y ∉ U) :
    ∃ g : C(X,ℝ), ∀ y, phaseOn L u k y = phaseOn K u h y + (g y : Angle) := by
  obtain ⟨A⟩ := H
  exact Standard.homotopy_correction
    (evaluateHom character A.toHomotopy (fun t y hz => avoid y (A.prop' t hz)))

theorem winding_move {U : Set (ℂ × ℝ)}
    (H : K.HomotopicWith L (fun M => range M ⊆ U)) (avoid : ∀ y, u y ∉ U)
    (a : Standard.Loops x) :
    Standard.winding (phaseOn L u k) a = Standard.winding (phaseOn K u h) a := by
  obtain ⟨g,e⟩ := move_correction (h := h) (k := k) H avoid
  exact Standard.winding_corrected g e a

end Berry

namespace PathBar
open Standard

def angleRoutes : Routes ((0,0) : Angle × Angle) := routes _

variable {T S : Coeff} (ht : T ≠ 0) (hs : S ≠ 0)

def angleCharacter : Loops ((0,0) : Angle × Angle) →* Coeff :=
  Standard.character (0,0) ContinuousMap.fst ContinuousMap.snd ht hs

theorem angle_transport (a b : C(X,Angle)) (p : Path x x) :
    Total.transport (a.prodMk b) angleRoutes (angleCharacter ht hs) p =
      T ^ winding b (loopClass p) * S ^ winding a (loopClass p) := by
  unfold Total.transport angleCharacter
  change T ^ winding _ _ * S ^ winding _ _ = _
  rw [winding_close,winding_close]
  rfl

theorem angle_agree {a b a' b' : C(X,Angle)}
    (ha : ∀ y, ∀ p : Path y y, winding a (loopClass p) = winding a' (loopClass p))
    (hb : ∀ y, ∀ p : Path y y, winding b (loopClass p) = winding b' (loopClass p)) :
    Total.Agree (a.prodMk b) angleRoutes (angleCharacter ht hs)
      (a'.prodMk b') angleRoutes (angleCharacter ht hs) := by
  intro y p
  rw [angle_transport,angle_transport,ha y p,hb y p]

end PathBar

end
end WildKnot
