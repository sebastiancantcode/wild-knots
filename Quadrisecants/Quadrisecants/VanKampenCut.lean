import Quadrisecants.VanKampen
import Quadrisecants.CutPushoutRange

/-!
# Applying two geometric covers to the finite cut

A collar identifies the group of the inside with the group of the
first open set of either cover. The two intersections need not have
identical group models. Use the images of both generating sets in the
inside group when deleting coordinates.
-/

namespace Quadrisecants.VanKampen
open Set CategoryTheory GrpCat CutLabels
noncomputable section

universe u

variable {X G : Type u} [TopologicalSpace X] [Group G] {x : X}

/-- A based cover together with the group identification for the inside. -/
structure Cut (G : Type u) [Group G] (x : X) where
  A : Set X
  B : Set X
  cover : interior A ∪ interior B = univ
  left : IsPathConnected A
  right : IsPathConnected B
  meet : IsPathConnected (A ∩ B)
  xa : x ∈ A
  xb : x ∈ B
  inside : G ≃* FundamentalGroup A ⟨x,xa⟩

namespace Cut

variable (C : Cut G x)

abbrev overlap := FundamentalGroup ↥(C.A ∩ C.B) ⟨x,C.xa,C.xb⟩
abbrev outside := FundamentalGroup C.B ⟨x,C.xb⟩

def surface : C.overlap →* G := C.inside.symm.toMonoidHom.comp
  (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left)
    (⟨x,C.xa,C.xb⟩ : ↥(C.A ∩ C.B)))

def other : C.overlap →* C.outside :=
  FundamentalGroup.map (ContinuousMap.inclusion inter_subset_right)
    (⟨x,C.xa,C.xb⟩ : ↥(C.A ∩ C.B))

def inclusion : G →* FundamentalGroup X x :=
  (FundamentalGroup.map (ContinuousMap.subtypeVal C.A) ⟨x,C.xa⟩).comp C.inside.toMonoidHom

def exterior : C.outside →* FundamentalGroup X x :=
  FundamentalGroup.map (ContinuousMap.subtypeVal C.B) ⟨x,C.xb⟩

theorem pushout : IsPushout (ofHom C.surface) (ofHom C.other)
    (ofHom C.inclusion) (ofHom C.exterior) := by
  have sq := isPushout_fundamentalGroup C.cover C.left C.right C.meet C.xa C.xb
  refine isPushout_of_cut_equiv sq (MulEquiv.refl C.overlap) C.inside ?_ rfl rfl
  apply MonoidHom.ext
  intro t
  exact (C.inside.apply_symm_apply _).symm

theorem generates (fg : Group.FG C.overlap) :
    ∃ T : Finset G, ∀ t, C.surface t ∈ Subgroup.closure (T : Set G) :=
  cut_generators (fg_cut_image C.surface fg)

theorem test (acyclic : Subsingleton (Group.Abelianization (FundamentalGroup X x)))
    (T : Finset G) (surf : ∀ t, C.surface t ∈ Subgroup.closure (T : Set G)) :
    ∀ χ : G →* Multiplicative ℤ, (∀ s ∈ T, χ s = 1) → χ = 1 :=
  test_of_gluing (gluesCharacters_of_isPushout C.pushout)
    (trivial_of_abelianization acyclic) T surf

end Cut
end
end Quadrisecants.VanKampen

namespace Quadrisecants.Family.Patch.Moving
open Set Metric Trace SupportDrop CutLabels VanKampen

universe u

variable {E X Y : Type u} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    {K L U : Set E} {w : Window K} {P₀ : Patch w L U} {ε : ℝ}
    (m : P₀.Moving ε) (h : Local.marked K = ∅) (c : Coordinates w)
    {O : Set E} (s : O ⊆ ball (0 : E) ε)
    [LocallyPathConnectedSpace ↥O] {o : O} {V : ι → Set ↥O}
    (F : BasedFrame o V)

include m h c s

/-- Two covers suffice. No gluing or pushout hypothesis is required. -/
theorem finite_range_of_covers
    (near : VanKampen.Cut (FundamentalGroup ↥O o) x)
    (whole : VanKampen.Cut (FundamentalGroup ↥O o) y)
    (A : F.Presentation (rho near.inclusion)
      (restricted (Patch.mapPoint P₀) (Patch.solid P₀) O))
    (acyclic : Subsingleton (Group.Abelianization (FundamentalGroup Y y)))
    (fn : Group.FG near.overlap) (fw : Group.FG whole.overlap)
    (hi : LocallyIndicable near.inclusion.range)
    (tree : TreeInput (FundamentalGroup ↥O o) near.inclusion.range) :
    Group.FG near.inclusion.range := by
  classical
  obtain ⟨N, hn⟩ := near.generates fn
  obtain ⟨W, hw⟩ := whole.generates fw
  have n : (N : Set (FundamentalGroup ↥O o)) ⊆ ↑(N ∪ W : Finset _) :=
    fun _ ht => Finset.mem_union.mpr (.inl ht)
  have k : (W : Set (FundamentalGroup ↥O o)) ⊆ ↑(N ∪ W : Finset _) :=
    fun _ ht => Finset.mem_union.mpr (.inr ht)
  exact finite_of_descent F A (m.transfer h c s A)
    (agree_of_isPushout near.pushout) (glues_of_isPushout near.pushout _) (N ∪ W)
    (fun t => Subgroup.closure_mono n (hn t))
    (whole.test acyclic _ (fun t => Subgroup.closure_mono k (hw t))) hi tree

end Quadrisecants.Family.Patch.Moving
