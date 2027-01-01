import Quadrisecants.CutFactor
import Quadrisecants.CutCollapseLabels
import Quadrisecants.UniversalDescent

/-!
# The finite image argument after affine transfer

The external tree statement is uniform in the crossed homomorphism.
It says that a proper stabilizer of zero can be separated by a
character or by retraction to a nontrivial group fixing a vertex.
-/

namespace Quadrisecants.CutLabels
open Projective SupportDrop Trace
noncomputable section

variable {G P S O : Type*} [Group G] [Group P] [Group S] [Group O]

def TreeInput (G H : Type*) [Group H] : Prop :=
  ∀ (δ : H → G →₀ MonoidAlgebra ℚ H), Crossed (MonoidAlgebra.of ℚ H) δ →
    ∀ W₀ : Subgroup H, (∀ w, w ∈ W₀ ↔ δ w = 0) →
      SplitsAway (fun (W : Subgroup H) => ∃ v : G →₀ MonoidAlgebra ℚ H, ∀ w : W, MonoidAlgebra.of ℚ H w.val • v + δ w.val = v) W₀

theorem finite_image {φ : G →* P} {ψ : O →* P} {i : S →* G} {j : S →* O}
    (agree : φ.comp i = ψ.comp j) (glue : Glues φ ψ i j (G →₀ MonoidAlgebra ℚ P))
    (L : Finset G) (surf : ∀ s, i s ∈ Subgroup.closure (L : Set G))
    (test : ∀ χ : G →* Multiplicative ℤ, (∀ s ∈ L, χ s = 1) → χ = 1)
    (hi : LocallyIndicable φ.range) (tree : TreeInput G φ.range)
    {z : G → G →₀ MonoidAlgebra ℚ P} (hz : Crossed (rho φ) z)
    (lift : ∀ g, (relations (rho φ)).mkQ (z g) = d (rho φ) g) :
    Group.FG φ.range := by
  obtain ⟨δ, hd, eq⟩ := descend_cut agree glue hz L surf
  have zero := zeroGroup_spec (zH_crossed hz) L
  have spec : ∀ w, w ∈ zeroGroup φ.rangeRestrict (zH φ z) L ↔ δ w = 0 := by
    intro w
    rw [zero w]
    constructor
    · rintro ⟨g, rfl, hg⟩
      exact (eq g).trans hg
    · intro hw
      obtain ⟨g, rfl⟩ := φ.rangeRestrict_surjective w
      exact ⟨g, rfl, (eq g).symm.trans hw⟩
  have split : SplitsAway (FixingVertex φ.rangeRestrict (zH φ z) L)
      (zeroGroup φ.rangeRestrict (zH φ z) L) := by
    intro proper
    rcases tree δ hd _ spec proper with free | ⟨W, hn, ⟨v, hv⟩, hr⟩
    · exact .inl free
    · right
      refine ⟨W, hn, ⟨v, ?_⟩, hr⟩
      intro w
      obtain ⟨g, e⟩ := φ.rangeRestrict_surjective w.val
      refine ⟨g, e, ?_⟩
      rw [← eq, rho, MonoidHom.comp_apply, e]
      exact hv w
  have det := detects_image φ.rangeRestrict_surjective L test
  exact (finite_cut (zH_mkQ lift) hi det zero split).2.2

variable {Y X ι : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [LocallyPathConnectedSpace Y] {o : Y} {U : ι → Set Y} (F : BasedFrame o U) {f : X → Y}

theorem finite_of_descent {φ : FundamentalGroup Y o →* P} {ψ : O →* P}
    {i : S →* FundamentalGroup Y o} {j : S →* O}
    (A : F.Presentation (rho φ) f) (ha : Descends A)
    (agree : φ.comp i = ψ.comp j)
    (glue : Glues φ ψ i j (FundamentalGroup Y o →₀ MonoidAlgebra ℚ P))
    (L : Finset (FundamentalGroup Y o))
    (surf : ∀ s, i s ∈ Subgroup.closure (L : Set (FundamentalGroup Y o)))
    (test : ∀ χ : FundamentalGroup Y o →* Multiplicative ℤ, (∀ s ∈ L, χ s = 1) → χ = 1)
    (hi : LocallyIndicable φ.range) (tree : TreeInput (FundamentalGroup Y o) φ.range) :
    Group.FG φ.range := by
  obtain ⟨_, hz, lift, _⟩ := F.lift_universal (rho φ) (A := A) ha
  exact finite_image agree glue L surf test hi tree hz lift

end
end Quadrisecants.CutLabels
