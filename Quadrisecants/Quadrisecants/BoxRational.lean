import Quadrisecants.LocalBox
import Quadrisecants.TailImages

/-!
# Rational evaluations on a shrinking arc and an expanding region

The one naturality law concerns pairs consisting of a compact interval
and an open convex set. Comparisons are required only modulo constants.
-/

namespace Quadrisecants.Family
open Set Metric Trace Projective TailEvaluation Patch.Faces Slides
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Set E}

structure ArcRegion (A : ParamArc L) where
  I : Set ℝ
  interval : ∃ a b, a ≤ b ∧ I = Icc a b
  sub : I ⊆ Icc A.a A.b
  J : Set E
  image : A.k '' I = J
  O : Set E
  op : IsOpen O
  cv : Convex ℝ O

namespace ArcRegion
variable {A : ParamArc L} (X Y : ArcRegion A)

abbrev exterior := X.I \ A.k ⁻¹' X.O

abbrev incl (arc : Y.I ⊆ X.I) (region : X.O ⊆ Y.O) :
    X.O \ X.J ⊆ Y.O \ Y.J := by
  have s : Y.J ⊆ X.J := Y.image.symm.subset.trans ((image_mono arc).trans X.image.subset)
  exact fun _ h => ⟨region h.1,fun h' => h.2 (s h')⟩

abbrev restrict (arc : Y.I ⊆ X.I) (region : X.O ⊆ Y.O) :
    Y.exterior ⊆ X.exterior := fun _ h => ⟨arc h.1,fun h' => h.2 (region h')⟩

end ArcRegion

structure RationalEvaluations (A : ParamArc L) where
  D : ∀ (X : ArcRegion A) (x : ↥(X.O \ X.J)),
    PG (rational x) →ₗ[ℚ] (↥X.exterior → ℚ)
  injective : ∀ (X : ArcRegion A) (x : ↥(X.O \ X.J)) (a : X.exterior),
    Function.Injective ((normalize a).comp (D X x))
  natural : ∀ (X Y : ArcRegion A) (arc : Y.I ⊆ X.I) (region : X.O ⊆ Y.O)
    (x : ↥(X.O \ X.J)) (g : FundamentalGroup ↥(X.O \ X.J) x),
    let f := ContinuousMap.inclusion (X.incl Y arc region)
    ∃ c : ℚ, ∀ z : Y.exterior,
      D X x (Projective.d (rational x) g) (Set.inclusion (X.restrict Y arc region) z) =
      D Y (f x) (Projective.d (rational (f x)) (FundamentalGroup.map f x g)) z + c

namespace LocalBox
variable {δ : ℝ} (C : LocalBox L δ)

def whole : ArcRegion C.A where
  I := Icc C.A.a C.A.b
  interval := ⟨_,_,C.A.base.1.trans C.A.base.2,rfl⟩
  sub := Subset.rfl
  J := L
  image := C.A.image
  O := C.D.B
  op := C.D.op
  cv := C.D.convex

variable [FiniteDimensional ℝ E]

private theorem cut_properties (s : Side) (z : E →ₗ[ℝ] ℝ) (a R : ℝ) :
    IsOpen (inwardRegion s z a (ball 0 R)) ∧ Convex ℝ (inwardRegion s z a (ball 0 R)) := by
  have cont := z.continuous_of_finiteDimensional
  cases s
  · exact ⟨isOpen_ball.inter (isOpen_lt continuous_const cont),
      (convex_ball _ _).inter (convex_halfSpace_gt z.isLinear _)⟩
  · exact ⟨isOpen_ball.inter (isOpen_lt cont continuous_const),
      (convex_ball _ _).inter (convex_halfSpace_lt z.isLinear _)⟩

def tail (q : C.A.exterior C.D.B) : ArcRegion C.A where
  I := C.A.interval q
  interval := by
    unfold ParamArc.interval
    split
    · exact ⟨_,_,q.property.1.2,rfl⟩
    · exact ⟨_,_,q.property.1.1,rfl⟩
  sub := C.A.interval_sub q.property.1
  J := C.A.tail q
  image := rfl
  O := C.D.faces.region C.A q
  op := (cut_properties _ _ _ _).1
  cv := (cut_properties _ _ _ _).2

theorem whole_sub (q : C.A.exterior C.D.B) : C.whole.O ⊆ (C.tail q).O :=
  C.D.faces.cut_in (C.A.tail_closed q.property.1) (C.A.tail_sub q.property.1)
    (show C.A.k q ∉ C.D.B from q.property.2) C.D.sub

private theorem additive {G X : Type*} [Group G] (d : PG (1 : G →* ℚ) →ₗ[ℚ] (X → ℚ))
    (x y : G) : ∃ c : ℚ, ∀ z, d (Projective.d 1 (x*y)) z =
      d (Projective.d 1 x) z + d (Projective.d 1 y) z + c := by
  refine ⟨0,fun z => ?_⟩
  rw [crossed_d (1 : G →* ℚ) x y]
  simp

theorem restricts (D : RationalEvaluations C.A) (o : ↥(C.D.B \ L))
    (q : C.A.exterior C.D.B) :
    C.D.faces.Restricts C.A C.D.sub (D.D C.whole o) q := by
  let f := C.D.faces.cutMap C.A C.D.sub q
  let d := D.D (C.tail q) (f o)
  refine ⟨fun g => d (Projective.d (rational (f o)) g),?_,?_⟩
  · exact additive d
  · exact D.natural C.whole (C.tail q) (C.tail q).sub (C.whole_sub q) o

end LocalBox
end
end Quadrisecants.Family
