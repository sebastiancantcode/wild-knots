import Quadrisecants.LoopAbelian

/-!
# The local condition in intrinsic coordinates

The abelianization condition is preserved by arbitrary precomposition
and postcomposition. In particular it passes from a relatively open
subset of a box to a ball in the original ambient space.
-/

namespace Quadrisecants.Trace
open Set
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def AbelianImage (f : C(X,Y)) : Prop :=
  ∀ (x : X) (g : FundamentalGroup X x), Group.Abelianization.of g = 1 →
    FundamentalGroup.map f x g = 1

theorem fundamental_comp (f : C(X,Y)) (g : C(Y,Z)) (x : X) (u : FundamentalGroup X x) :
    FundamentalGroup.map (g.comp f) x u =
      FundamentalGroup.map g (f x) (FundamentalGroup.map f x u) := by
  change FundamentalGroup.fromPath ((FundamentalGroup.toPath u).map (g.comp f)) =
    FundamentalGroup.fromPath (((FundamentalGroup.toPath u).map f).map g)
  obtain ⟨p,hp⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath u)
  rw [← hp]
  rfl

theorem AbelianImage.pre {g : C(Y,Z)} (h : AbelianImage g) (f : C(X,Y)) :
    AbelianImage (g.comp f) := by
  intro x u hu
  rw [fundamental_comp]
  apply h (f x)
  let φ := Group.Abelianization.of.comp (FundamentalGroup.map f x)
  change φ u = 1
  rw [← Group.Abelianization.lift_apply_of φ u,hu,map_one]

theorem AbelianImage.post {f : C(X,Y)} (h : AbelianImage f) (g : C(Y,Z)) :
    AbelianImage (g.comp f) := by
  intro x u hu
  rw [fundamental_comp,h x u hu,map_one]

theorem abelian_of_kills {W : Set Y} {f : C(Y,Z)}
    (h : ∀ (o : Y) (ho : o ∈ W), KillsNullHomology ho (FundamentalGroup.map f o)) :
    AbelianImage (f.comp (ContinuousMap.subtypeVal W)) := by
  rintro ⟨o,ho⟩ u hu
  rw [fundamental_comp]
  exact h o ho u hu

def AbelianIn {A B : Set X} (s : A ⊆ B) : Prop :=
  AbelianImage (ContinuousMap.inclusion s)

theorem AbelianIn.mono {A B C D : Set X} {s : B ⊆ C}
    (h : AbelianIn s) (left : A ⊆ B) (right : C ⊆ D) :
    AbelianIn (left.trans (s.trans right)) :=
  (AbelianImage.pre h (ContinuousMap.inclusion left)).post (ContinuousMap.inclusion right)

theorem abelian_of_relative {A B L U : Set X} (s : A ⊆ B) (t : B ⊆ U)
    (h : ∀ (o : ↥(B \ L)) (ho : o ∈ (Subtype.val ⁻¹' A : Set ↥(B \ L))),
      KillsNullHomology ho (FundamentalGroup.map (ContinuousMap.inclusion
        (sdiff_subset_sdiff_left (t := L) t)) o)) :
    AbelianIn (sdiff_subset_sdiff_left (t := L) (s.trans t)) := by
  let j : C(↥(A \ L), ↥(Subtype.val ⁻¹' A : Set ↥(B \ L))) :=
    ⟨fun x => ⟨⟨x.val,s x.property.1,x.property.2⟩,x.property.1⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  exact (abelian_of_kills h).pre j

end
end Quadrisecants.Trace
