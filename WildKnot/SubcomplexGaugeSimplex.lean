module

public import WildKnot.SubcomplexGaugeAngles

@[expose] public section

/-!
# Real lifts and Laurent transport on small simplices

A compact common neighborhood has one mesh bound which works for both
angles and every simplex. The lift on a simplex need not be compatible
with the lifts on its faces. Their differences give the integral transition
numbers. Restriction commutes with composition and cannot lower the weight.
-/

namespace WildKnot.Chains.AngularChange
open Topology AngularAxis MV
noncomputable section

theorem real_lift {Y : Type} [TopologicalSpace Y] (f : C(Y, Angle)) (u : Angle)
    (h : ∀ y, dist (f y) u < 1/2) :
    ∃ a : C(Y, ℝ), (∀ y, (a y : Angle) = f y) ∧
      ∀ y, |a y - representative u| = dist (f y) u := by
  have normHalf : ‖halfTurn‖ = 1/2 := by
    rw [halfTurn, AddCircle.norm_half_period_eq,abs_one]
  have hn (y : Y) : f y - u ≠ halfTurn := by
    intro he
    have hy := h y
    rw [dist_eq_norm,he,normHalf] at hy
    exact lt_irrefl _ hy
  let a : C(Y, ℝ) := ⟨fun y => representative u + (representative (f y - u) - 1), by
    apply continuous_const.add
    refine Continuous.sub ?_ continuous_const
    rw [continuous_iff_continuousAt]
    intro y
    have he : ContinuousAt (fun z => f z - u) y := f.continuous.continuousAt.sub continuousAt_const
    exact (representative_cont (hn y)).comp_of_eq he rfl⟩
  have hc (y : Y) : ((representative (f y - u) - 1 : ℝ) : Angle) = f y - u := by
    rw [AddCircle.coe_sub, representative_coe,AddCircle.coe_period,sub_zero]
  refine ⟨a,?_,?_⟩
  · intro y
    change ((representative u + (representative (f y - u) - 1) : ℝ) : Angle) = _
    rw [AddCircle.coe_add,representative_coe,hc,add_sub_cancel]
  · intro y
    have hr := (AddCircle.equivIco (1 : ℝ) (1/2) (f y-u)).property
    change 1/2 ≤ representative (f y-u) ∧ representative (f y-u) < 1/2 + 1 at hr
    change |representative u + (representative (f y-u) - 1) - representative u| = _
    rw [add_sub_cancel_left,dist_eq_norm,← (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr
      (show |representative (f y-u)-1| ≤ |(1:ℝ)|/2 by rw [abs_one,abs_le]; constructor <;> linarith),
      hc]

/-- Lift any sufficiently small simplex. The scale applies simultaneously in
all dimensions and the lift has the prescribed oscillation. -/
theorem mesh {q : AngularAxis} {s : BallFamily} (h : s.outer ⊆ q.domain)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Y : Type) [TopologicalSpace Y] [Nonempty Y] (σ : C(Y,s.outer)),
      (∀ y z, dist (σ y) (σ z) < δ) →
      ∃ a : C(Y,ℝ), (∀ y, (a y : Angle) = q.angle (σ y)) ∧
        ∀ y z, |a y - a z| < ε := by
  let : CompactSpace s.outer := isCompact_iff_compactSpace.mp s.compact
  let f : C(s.outer,Angle) := ⟨fun x => q.angle x, by
    rw [continuous_iff_continuousAt]
    intro x
    exact (q.continuousAt (h x.property)).comp continuousAt_subtypeVal⟩
  obtain ⟨δ,hd,hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (min (1/2) (ε/2))
      (lt_min (by norm_num) (half_pos he))
  refine ⟨δ,hd,?_⟩
  intro Y _ hy σ hs
  obtain ⟨z⟩ := hy
  obtain ⟨a,ha,hw⟩ := real_lift (f.comp σ) (f (σ z))
    (fun y => (lt_min_iff.mp (hδ (hs y z))).1)
  refine ⟨a,ha,?_⟩
  have hx (x : Y) : |a x - representative (f (σ z))| < ε/2 :=
    (hw x).trans_lt (lt_min_iff.mp (hδ (hs x z))).2
  intro x y
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp (hx x),abs_lt.mp (hx y)]

theorem common_mesh {q p : AngularAxis} {s : BallFamily} (h : s.outer ⊆ q.domain ∩ p.domain)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (Y : Type) [TopologicalSpace Y] [Nonempty Y] (σ : C(Y,s.outer)),
      (∀ y z, dist (σ y) (σ z) < δ) →
      ∃ a b : C(Y,ℝ), (∀ y, (a y : Angle) = q.angle (σ y)) ∧
        (∀ y, (b y : Angle) = p.angle (σ y)) ∧
        (∀ y z, |a y - a z| < ε) ∧ (∀ y z, |b y - b z| < ε) := by
  obtain ⟨δ,hδ,f⟩ := mesh (q := q) (s := s) (fun _ hi => (h hi).1) he
  obtain ⟨η,hη,g⟩ := mesh (q := p) (s := s) (fun _ hi => (h hi).2) he
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro Y _ _ σ hs
  obtain ⟨a,ha,ha'⟩ := f Y σ (fun y z => (lt_min_iff.mp (hs y z)).1)
  obtain ⟨b,hb,hb'⟩ := g Y σ (fun y z => (lt_min_iff.mp (hs y z)).2)
  exact ⟨a,b,ha,hb,ha',hb'⟩

variable {Y Z W : Type} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]

/-- An incidence map from a face into the simplex in a parallel angular frame. -/
structure Restriction (a : C(Y,ℝ)) (b : C(Z,ℝ)) where
  face : C(Z,Y)
  agrees : ∀ z, (a (face z) : Angle) = (b z : Angle)

namespace Restriction
variable {a : C(Y,ℝ)} {b : C(Z,ℝ)} {c : C(W,ℝ)} (A : Restriction a b)

def comp (B : Restriction b c) : Restriction a c :=
  ⟨A.face.comp B.face,fun z => (A.agrees (B.face z)).trans (B.agrees z)⟩

variable [ConnectedSpace Z]

theorem exists_shift : ∃ n : ℤ, ∀ z, a (A.face z) - b z = n := by
  apply period_exists (a.comp A.face - b)
  intro z
  change ((a (A.face z) - b z : ℝ) : Angle) = 0
  rw [AddCircle.coe_sub,A.agrees,sub_self]

def shift : ℤ := A.exists_shift.choose

theorem delta (z : Z) : a (A.face z) - b z = A.shift := A.exists_shift.choose_spec z

theorem add [ConnectedSpace W] (B : Restriction b c) :
    (A.comp B).shift = A.shift + B.shift := by
  obtain ⟨z⟩ := (inferInstance : Nonempty W)
  apply Int.cast_injective (α := ℝ)
  rw [Int.cast_add,← (A.comp B).delta z,← A.delta (B.face z),← B.delta z]
  change a (A.face (B.face z)) - c z = _
  abel

theorem weight [CompactSpace Y] [Nonempty Y] [CompactSpace Z] (r : ℕ) (k : ℤ) :
    r * minimum a ≤ r * minimum b + ((multiplier r k A.shift).order : ℝ) := by
  rw [multiplier_order,Int.cast_mul,Int.cast_natCast]
  obtain ⟨z,hz⟩ := min_attained b
  have h : minimum a ≤ minimum b + A.shift := by
    linarith [A.delta z,minimum_le a (A.face z)]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg r)).trans (by apply le_of_eq; ring)


/-- Laurent parallel transport along a single incidence. -/
def transport (r : ℕ) (k : ℤ) : Coeff := multiplier r k A.shift

theorem transport_comp [ConnectedSpace W] (B : Restriction b c) (r : ℕ) (k l : ℤ) :
    (A.comp B).transport r (k+l) = A.transport r k * B.transport r l := by
  rw [transport,transport,transport,A.add,multiplier_add]

end Restriction

variable {X ι κ α β : Type} [TopologicalSpace X] {G : AngularChange X}
    {w : ι → ℝ} {v : κ → ℝ} {w' : α → ℝ} {v' : β → ℝ}
    {U : Set ι} {V : Set κ} {U' : Set α} {V' : Set β} {r : ℕ}
    [CompactSpace Y] [ConnectedSpace Y] [CompactSpace Z] [ConnectedSpace Z]
    {F : Frames G Y r w v U V} {H : Frames G Z r w' v' U' V'}

/-- A geometric face embedding and its two meridional transport integers.
The angular lifts of the large and small simplices can be arbitrary. -/
structure Incidence (F : Frames G Y r w v U V) (H : Frames G Z r w' v' U' V')
    (i : U) (j : U') where
  face : C(Z,Y)
  equal : ∀ z, F.cell i (face z) = H.cell j z
  orientation : Coeff
  old_meridian : ℤ
  new_meridian : ℤ
  meridian : F.meridian i + new_meridian = H.meridian j + old_meridian

namespace Incidence
variable {i : U} {j : U'} (h : Incidence F H i j)

def old : Restriction (F.old i) (H.old j) where
  face := h.face
  agrees z := by rw [F.old_lift,H.old_lift,h.equal]

def new : Restriction (F.new i) (H.new j) where
  face := h.face
  agrees z := by rw [F.new_lift,H.new_lift,h.equal]

def left : Coeff := h.orientation * h.old.transport r h.old_meridian

def right : Coeff := h.orientation * h.new.transport r h.new_meridian

theorem comparison (A : Operator w w' 0) (B : Operator v v' 0)
    (ha : A.entry i.val j.val = h.left)
    (hb : B.entry (F.index i).val (H.index j).val = h.right) :
    F.Face H A B i j := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Z)
  exact Or.inr ⟨h.face z,z,h.orientation,h.old_meridian,h.new_meridian,
    h.old.shift,h.new.shift,h.equal z,h.old.delta z,h.new.delta z,h.meridian,ha,hb⟩

end Incidence

theorem Frames.compatible_of_faces (A : Operator w w' 0) (B : Operator v v' 0)
    (h : ∀ i : U, ∀ j : U',
      (A.entry i.val j.val = 0 ∧ B.entry (F.index i).val (H.index j).val = 0) ∨
        ∃ c : Incidence F H i j, A.entry i.val j.val = c.left ∧
          B.entry (F.index i).val (H.index j).val = c.right) :
    F.gauge.Compatible H.gauge A B := by
  apply F.compatible H
  intro i j
  rcases h i j with hz | ⟨c,ha,hb⟩
  · exact Or.inl hz
  · exact c.comparison A B ha hb

end
end WildKnot.Chains.AngularChange
