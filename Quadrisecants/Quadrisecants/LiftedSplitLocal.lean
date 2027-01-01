import Quadrisecants.LiftedSplitModel
import Quadrisecants.LiftedSplitRegion
import Quadrisecants.GridSupportCells

/-!
# Recovering kernel periods from arbitrarily fine edge words

The mesh and the compact support can depend on a finite list of
multiplication relations and comparison homotopies.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set SupportDrop
noncomputable section

universe u
variable {Γ G J S : Type u} [Group Γ] [Group G] [Group J] [Group S]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
  {U V K : Set Space} {n : ℕ}

theorem matched_corner {τ : Edge → Γ} {κ : Edge → S} {ω : S →* Γ}
    (matchE : ∀ e, edgeCell n e ⊆ U → τ e = ω (κ e)) {a b c : Axis}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) {p : Cube}
    (hp : faceCell n (c,p) ⊆ U) : Matched τ ω κ (cornerPath a b p) := by
  apply Subgroup.mul_mem
  · exact Subgroup.subset_closure ⟨_, matchE _ ((edgeCell_face n ac p).trans hp), rfl⟩
  · have sub := edgeCell_face_below n bc ab.symm ac.symm (tip (a,p))
    rw [below_tip] at sub
    exact Subgroup.subset_closure ⟨_,matchE _ (sub.trans hp),rfl⟩

def labels (ω : S →* Γ) (τ : Edge → Γ) (κ : Edge → S)
    (flat : ∀ f, faceCell n f ⊆ K → Square τ f)
    (overlap : ∀ f, faceCell n f ⊆ U ∩ V → Square κ f)
    (matchE : ∀ e, edgeCell n e ⊆ U ∩ V → τ e = ω (κ e)) :
    Labels ω (region n K) (regionSide n K U) (regionSide n K V) where
  τ := τ
  κ := κ
  flat := flat
  overlap f hf := by
    have h : faceCell n f.val ⊆ U ∩ V := subset_inter hf.1 hf.2
    obtain ⟨⟨a,p⟩,hf⟩ := f
    have b : a.prev ≠ a := by cases a <;> decide
    have c : a.next ≠ a := by cases a <;> decide
    have bc : a.prev ≠ a.next := by cases a <;> decide
    exact ⟨overlap _ h, matched_corner matchE bc b c h, matched_corner matchE bc.symm c b h⟩

def ArbitrarilyFine (φ : G →* Γ) (ψ : J →* Γ) (i : S →* G) (j : S →* J)
    (U V : Set Space) : Prop :=
  ∀ (X : Finset S) (Y : Finset (G × G)) (Z : Finset (J × J)),
    ∃ K : Set Space, IsCompact K ∧ IsPreconnected Kᶜ ∧ K ⊆ U ∪ V ∧
      ∀ N : ℕ, ∃ n ≥ N, ∃ L : Labels (φ.comp i) (region n K)
        (regionSide n K U) (regionSide n K V),
        Nonempty (Words φ ψ i j X Y Z _ _ _ L)

theorem ArbitrarilyFine.realization (data : ArbitrarilyFine φ ψ i j U V)
    (ou : IsOpen U) (ov : IsOpen V) (X Y Z) :
    Nonempty (Realization φ ψ i j X Y Z) := by
  obtain ⟨K,hk,pc,sub,large⟩ := data X Y Z
  obtain ⟨N,hN⟩ := region_split hk ou ov sub
  obtain ⟨n,hn,L,⟨W⟩⟩ := large N
  let _ := finite_region hk n
  exact ⟨W.realize (connected_region pc n) (hN n hn)⟩

open CategoryTheory GrpCat in
theorem ArbitrarilyFine.periods {T : Type*} (data : ArbitrarilyFine φ ψ i j U V)
    (ou : IsOpen U) (ov : IsOpen V)
    (p : IsPushout (ofHom i) (ofHom j) (ofHom φ) (ofHom ψ))
    (B : S ≃* FreeGroup T) (hi : LocallyIndicable Γ) :
    Nonempty (LiftedPaths.KernelPeriods φ) :=
  of_finite p B hi (data.realization ou ov)

end
end Quadrisecants.LiftedSplit.Grid.Twist
