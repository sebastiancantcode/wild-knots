import Quadrisecants.EndCollarRadial
import Quadrisecants.EndCollarPunctures

/-!
# One or two planes on the boundary sphere

No classification of the complement of the disks is needed. The radial
retraction embeds its fundamental group into that of the sphere minus
the centers. The latter is trivial or cyclic.
-/

namespace Quadrisecants.EndCollar
open Set Topology Trace unitInterval Wild Local
noncomputable section

universe u

theorem AbelianLoops.of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : AbelianLoops Y) (a : C(X,Y)) (b : C(Y,X))
    (e : b.comp a = ContinuousMap.id X) : AbelianLoops X := by
  have hom := (h.image b).pre a
  rw [e] at hom
  intro x g hg
  have eq : FundamentalGroup.map (ContinuousMap.id X) x g = g := by
    obtain ⟨p⟩ := g
    induction p using Path.Homotopic.Quotient.ind
    rfl
  exact eq.symm.trans (hom x g hg)

variable {S N : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace N]
    {ι : Type*} [Finite ι] {d : ι → ℂ → S}

theorem abelian_section (chart : ∀ z : S, Nonempty (↥({z}ᶜ : Set S) ≃ₜ ℂ))
    (op : ∀ i, IsOpenEmbedding (d i))
    (sep : Pairwise (fun i j => Disjoint (range (d i)) (range (d j))))
    (two : ∃ i j : ι, ∀ k, k = i ∨ k = j)
    (r : ℝ) (hr : 0 < r) : AbelianLoops ↥(disks d r)ᶜ := by
  obtain ⟨sub,g,e⟩ := retract_disks op sep hr
  apply AbelianLoops.of_retract _ (ContinuousMap.inclusion sub) g e
  obtain ⟨i,j,all⟩ := two
  have eq : centers d = {d i 0,d j 0} := by
    ext x
    constructor
    · rintro ⟨k,rfl⟩
      rcases all k with rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h|h)
      · exact ⟨i,Eq.symm h⟩
      · exact ⟨j,Eq.symm h⟩
  rw [eq]
  exact abelian_punctures chart _ _

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace S] [CompactSpace N] [T2Space N]
    {K L J O U : Set Y} {p : Y} {Λ : Set N} {c : C(S × I,N)}

theorem Retained.of_sphere (R : Retained K L J O p U) (e : ↥Λᶜ ≃ₜ ↥(L \ J))
    (inj : Function.Injective c) (near : Λ ⊆ interior (range c))
    (free : ∀ q : S × I, 0 < q.2 → c q ∉ Λ)
    (chart : ∀ z : S, Nonempty (↥({z}ᶜ : Set S) ≃ₜ ℂ))
    (op : ∀ i, IsOpenEmbedding (d i))
    (sep : Pairwise (fun i j => Disjoint (range (d i)) (range (d j))))
    (two : ∃ i j : ι, ∀ k, k = i ∨ k = j)
    (cov : ∀ z, c (z,0) ∉ Λ ↔ z ∈ ⋃ i, range (d i)) :
    HasEnd.{u} K p (U \ K) :=
  R.of_planes e inj near free op cov (abelian_section chart op sep two)

theorem flat_of_embedded [T2Space Y] {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (cannon : CannonCriterion E)
    {j : E → Y} (emb : IsEmbedding j)
    {f : ℝ → E} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (ends : ∀ p ∈ f '' Icc a b, ∀ ε : ℝ, 0 < ε →
      HasEnd.{u} (j '' (f '' Icc a b)) (j p)
        ((j '' Metric.ball p ε) \ (j '' (f '' Icc a b)))) :
    ∀ t ∈ Ioo a b, FlatAt (f '' Icc a b) (f t) := by
  apply cannon f a b hab hf hi
  apply uniform_of_local (isCompact_Icc.image_of_continuousOn hf)
  intro p hp
  apply local_of_embedded.{u} emb
  intro ε hε
  rw [image_sdiff emb.injective]
  exact ends p hp ε hε

end
end Quadrisecants.EndCollar
