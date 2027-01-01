import Quadrisecants.LiftedSplitCaps
import Quadrisecants.LiftedSplitCone

/-!
# Finite local data sufficient for the equivariant period

Only finitely many paths and homotopies are needed at once. The choices
on the two sides need not coincide on a surface generator. It suffices
that their differences from the chosen surface path bound on their
respective sides. The two group homomorphisms may have kernels.
-/

namespace Quadrisecants.LiftedSplit
open CutLabels Projective SupportDrop
noncomputable section

universe u

theorem from_support {I N R : Type*} [Ring R] [AddCommGroup N] [Module R N]
    (f : (I →₀ R) →ₗ[R] N) (M : Submodule R N) (x : I →₀ R)
    (h : ∀ i ∈ x.support, f (Finsupp.single i 1) ∈ M) : f x ∈ M := by
  rw [← Finsupp.sum_single x, map_finsuppSum, Finsupp.sum]
  apply Submodule.sum_mem
  intro i hi
  rw [show Finsupp.single i (x i) = x i • (Finsupp.single i 1 : I →₀ R) from by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul]
  exact M.smul_mem _ (h i hi)

variable {G J S Γ : Type u} [Group G] [Group J] [Group S] [Group Γ]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
local notation "Λ" => MonoidAlgebra ℚ Γ

theorem side_filling {B : Type*} (φ : G →* Γ) (i : S →* G)
    (s : (S →₀ Λ) →ₗ[Λ] B →₀ Λ) (g : (G →₀ Λ) →ₗ[Λ] B →₀ Λ)
    (M : Submodule Λ (B →₀ Λ)) (x : S →₀ Λ) (a : G × G →₀ Λ)
    (ha : Bar.d₂ (rho φ) a = Bar.edge i x)
    (compare : ∀ t ∈ x.support,
      s (Finsupp.single t 1) - g (Finsupp.single (i t) 1) ∈ M)
    (triangles : ∀ p ∈ a.support, g (relation (rho φ) p) ∈ M) : s x ∈ M := by
  have h : s x - g (Bar.edge i x) ∈ M := by
    apply from_support (s - g.comp (Bar.edge i)) M x
    intro t ht
    rw [LinearMap.sub_apply, LinearMap.comp_apply, Bar.edge, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
    exact compare t ht
  have hg : g (Bar.edge i x) ∈ M := by
    rw [← ha]
    apply from_support (g.comp (Bar.d₂ (rho φ))) M a
    intro p hp
    rw [LinearMap.comp_apply, Bar.d₂, Finsupp.linearCombination_single, one_smul]
    exact triangles p hp
  simpa only [sub_add_cancel] using M.add_mem h hg

def CubicalCut.bounds {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℚ Γ) M]
    (P : CubicalCut Γ M) (U : Set P.A) : Submodule Λ (P.B →₀ Λ) :=
  (Finsupp.supported Λ Λ U).map P.d

/-- Each index set prescribes a finite list of homotopies to realize.
There is no common model required across different lists. -/
structure Realization (φ : G →* Γ) (ψ : J →* Γ) (i : S →* G) (j : S →* J)
    (X : Finset S) (Y : Finset (G × G)) (Z : Finset (J × J)) where
  P : CubicalCut Γ (PG (rho (φ.comp i)))
  seam : (S →₀ Λ) →ₗ[Λ] P.B →₀ Λ
  left : (G →₀ Λ) →ₗ[Λ] P.B →₀ Λ
  right : (J →₀ Λ) →ₗ[Λ] P.B →₀ Λ
  read : ∀ s ∈ X, P.q (seam (Finsupp.single s 1)) = d (rho (φ.comp i)) s
  compareLeft : ∀ s ∈ X,
    seam (Finsupp.single s 1) - left (Finsupp.single (i s) 1) ∈ P.bounds P.inside
  compareRight : ∀ s ∈ X,
    seam (Finsupp.single s 1) - right (Finsupp.single (j s) 1) ∈ P.bounds P.outside
  trianglesLeft : ∀ p ∈ Y, left (relation (rho φ) p) ∈ P.bounds P.inside
  trianglesRight : ∀ p ∈ Z, right (relation (rho ψ) p) ∈ P.bounds P.outside

theorem Realization.caps (x : S →₀ Λ) (a : G × G →₀ Λ) (b : J × J →₀ Λ)
    (ha : Bar.d₂ (rho φ) a = Bar.edge i x) (hb : Bar.d₂ (rho ψ) b = Bar.edge j x)
    (P : Realization φ ψ i j x.support a.support b.support) :
    Nonempty (Caps Γ ((relations (rho (φ.comp i))).mkQ x)) := by
  obtain ⟨u,hu,eu⟩ := side_filling φ i P.seam P.left (P.P.bounds P.P.inside) x a ha
    P.compareLeft P.trianglesLeft
  obtain ⟨v,hv,ev⟩ := side_filling ψ j P.seam P.right (P.P.bounds P.P.outside) x b hb
    P.compareRight P.trianglesRight
  have read : P.P.q (P.seam x) = (relations (rho (φ.comp i))).mkQ x := by
    apply sub_eq_zero.mp
    let f := P.P.q.comp P.seam - (relations (rho (φ.comp i))).mkQ
    apply LinearMap.mem_ker.mp (from_support LinearMap.id f.ker x ?_)
    intro s hs
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (P.read s hs))
  refine ⟨⟨P.P, u, -v, hu, Submodule.neg_mem _ hv, ?_, ?_⟩⟩
  · rw [map_neg, eu, ev, add_neg_cancel]
  · rw [eu, read]

theorem caps_of_finite (sq : φ.comp i = ψ.comp j)
    (localData : ∀ X Y Z, Nonempty (Realization φ ψ i j X Y Z))
    (w) (hw : signed sq w = 0) : Nonempty (Caps Γ w) := by
  obtain ⟨x,rfl⟩ := (relations (rho (φ.comp i))).mkQ_surjective w
  rw [signed_mkQ] at hw
  have l : (relations (rho φ)).mkQ (Bar.edge i x) = 0 := congrArg Prod.fst hw
  have r : -(relations (rho ψ)).mkQ (Bar.edge j x) = 0 := congrArg Prod.snd hw
  obtain ⟨a,ha⟩ := (Bar.zero_iff _ _).mp l
  obtain ⟨b,hb⟩ := (Bar.zero_iff _ _).mp (neg_eq_zero.mp r)
  obtain ⟨P⟩ := localData x.support a.support b.support
  exact P.caps x a b ha hb

open CategoryTheory GrpCat in
theorem of_finite {T : Type*}
    (p : IsPushout (ofHom i) (ofHom j) (ofHom φ) (ofHom ψ))
    (B : S ≃* FreeGroup T) (hi : LocallyIndicable Γ)
    (localData : ∀ X Y Z, Nonempty (Realization φ ψ i j X Y Z)) :
    Nonempty (LiftedPaths.KernelPeriods φ) :=
  of_caps p B hi (fun w _ hw => caps_of_finite _ localData w hw)

end
end Quadrisecants.LiftedSplit
