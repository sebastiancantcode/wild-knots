import Quadrisecants.CutLabelsStabilizer
import Quadrisecants.LocalIndicable

/-!
# Integral characters and the distinguished vertex

We only use the following consequence of a free product decomposition.
If the distinguished factor is proper then either a free generator
gives a character or a nontrivial vertex factor admits a retraction
killing the distinguished factor. The test on the surface characters
excludes both possibilities.
-/

namespace Quadrisecants.CutLabels
open Projective SupportDrop
noncomputable section

variable {G H : Type*} [Group G] [Group H] {K W₀ W : Subgroup H}

/-- Restriction to K detects whether an integral character is zero. -/
def DetectsCharacters (K : Subgroup H) : Prop :=
  ∀ χ : H →* Multiplicative ℤ, K ≤ χ.ker → χ = 1

/-- A test on the original surface generators descends to the image group. -/
theorem detects_image {φ : G →* H} (sur : Function.Surjective φ) (S : Finset G)
    (test : ∀ χ : G →* Multiplicative ℤ, (∀ s ∈ S, χ s = 1) → χ = 1) :
    DetectsCharacters (subgroup φ S) := by
  intro χ hχ
  have h := test (χ.comp φ) fun _ hs => MonoidHom.mem_ker.mp (hχ (image_mem φ hs))
  ext x
  obtain ⟨g, rfl⟩ := sur x
  exact DFunLike.congr_fun h g

/-- A finitely generated retract killed on K has to be trivial.
A nonzero character of the retract would pull back to H. -/
theorem DetectsCharacters.retract_bot (test : DetectsCharacters K)
    (hi : LocallyIndicable H) (fg : W.FG) (r : H →* W) (hr : ∀ w : W, r w = w)
    (kill : K ≤ r.ker) : W = ⊥ := by
  by_contra h
  obtain ⟨χ, onto⟩ := hi W fg ((Subgroup.nontrivial_iff_ne_bot W).mpr h)
  have trivial : χ.comp r = 1 := by
    apply test
    intro k hk
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.mem_ker.mp (kill hk), map_one]
  obtain ⟨n, hn⟩ := exists_ne (1 : Multiplicative ℤ)
  obtain ⟨w, rfl⟩ := onto n
  apply hn
  have hw := DFunLike.congr_fun trivial w.val
  rwa [MonoidHom.comp_apply, hr w, MonoidHom.one_apply] at hw

/-- The part of the tree splitting used in the character argument.
The predicate V records which subgroups occur as vertex groups. -/
def SplitsAway (V : Subgroup H → Prop) (W₀ : Subgroup H) : Prop :=
  W₀ ≠ ⊤ →
    (∃ χ : H →* Multiplicative ℤ, W₀ ≤ χ.ker ∧ χ ≠ 1) ∨
    ∃ W : Subgroup H, W ≠ ⊥ ∧ V W ∧ ∃ r : H →* W, (∀ w : W, r w = w) ∧ W₀ ≤ r.ker

/-- A free product gives the alternative using only generation,
retractions onto the other factors and extension of characters on
the free basis. Neither index set is assumed finite. -/
theorem splitsAway_of_factors {V : Subgroup H → Prop} {ι β : Type*}
    (A : ι → Subgroup H) (free : β → H) (vertex : ∀ i, V (A i))
    (gen : ∀ L : Subgroup H, W₀ ≤ L → (∀ i, A i ≤ L) → (∀ j, free j ∈ L) → L = ⊤)
    (retract : ∀ i, ∃ r : H →* A i, (∀ w : A i, r w = w) ∧ W₀ ≤ r.ker)
    (extend : ∀ f : β → Multiplicative ℤ,
      ∃ χ : H →* Multiplicative ℤ, W₀ ≤ χ.ker ∧ ∀ j, χ (free j) = f j) :
    SplitsAway V W₀ := by
  intro proper
  by_cases e : Nonempty β
  · obtain ⟨j⟩ := e
    obtain ⟨n, hn⟩ := exists_ne (1 : Multiplicative ℤ)
    obtain ⟨χ, kill, vals⟩ := extend (fun _ => n)
    exact .inl ⟨χ, kill, fun h => hn ((vals j).symm.trans (DFunLike.congr_fun h _))⟩
  · right
    by_contra h
    apply proper
    refine gen W₀ le_rfl (fun i => ?_) (fun j => (e ⟨j⟩).elim)
    have bot : A i = ⊥ := by_contra fun hn => h ⟨A i, hn, vertex i, retract i⟩
    rw [bot]
    exact bot_le

theorem DetectsCharacters.collapse (test : DetectsCharacters K) (hi : LocallyIndicable H)
    {V : Subgroup H → Prop} (sub : K ≤ W₀) (split : SplitsAway V W₀)
    (fg : ∀ W : Subgroup H, V W → ∀ r : H →* W, (∀ w : W, r w = w) → W.FG) :
    W₀ = ⊤ := by
  by_contra proper
  rcases split proper with ⟨χ, kill, hχ⟩ | ⟨W, hn, v, r, hr, kill⟩
  · exact hχ (test χ (sub.trans kill))
  · exact hn (test.retract_bot hi (fg W v r hr) r hr (sub.trans kill))

end
end Quadrisecants.CutLabels
