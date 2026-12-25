module

public import WildKnot.MayerAxes
public import WildKnot.Reduction

@[expose] public section

/-!
# Cutting out a repeated block

All cuts are taken in one completed complex. Only incidence conditions on
the pieces and chain comparisons at the cuts are needed for the splitting.
The proof keeps both end groups arbitrary until it has constructed the
direct-sum isomorphism.
-/

namespace WildKnot.MV
open Chains Module
noncomputable section

/-- The composite of two chain maps is homotopic to the identity in the
degrees relevant to H₀ and H₁. -/
structure Retracts {A B : Chain} (F : Map A B) (G : Map B A) where
  h₀ : A.C₀ →ₗ[Coeff] A.C₁
  h₁ : A.C₁ →ₗ[Coeff] A.C₂
  eq₀ : ∀ x, x = G.f₀ (F.f₀ x) + A.d₁ (h₀ x)
  eq₁ : ∀ x, x = G.f₁ (F.f₁ x) + A.d₂ (h₁ x) + h₀ (A.d₁ x)

namespace Retracts

variable {A B : Chain} {F : Map A B} {G : Map B A} (H : Retracts F G)

include H

theorem onto (hb : Function.Surjective B.d₁) : Function.Surjective A.d₁ := by
  intro x
  obtain ⟨y,hy⟩ := hb (F.f₀ x)
  exact ⟨G.f₁ y + H.h₀ x, by rw [map_add,G.comm₁,hy,← H.eq₀]⟩

theorem leftInverse : Function.LeftInverse G.induced F.induced := by
  intro u
  obtain ⟨x,hx,rfl⟩ := A.represent u
  symm
  rw [F.induced_cls,G.induced_cls,A.cls_eq]
  have h := H.eq₁ x
  rw [hx,map_zero,add_zero] at h
  refine ⟨H.h₁ x, ?_⟩
  conv_rhs => lhs; rw [h]
  abel

theorem exact (hb : Function.Exact B.d₂ B.d₁) : Function.Exact A.d₂ A.d₁ := by
  have hs := B.vanishing.mpr hb
  exact A.vanishing.mp ⟨fun x y => H.leftInverse.injective (hs.elim _ _)⟩

def equiv (K : Retracts G F) : A.H₁ ≃ₗ[Coeff] B.H₁ :=
  LinearEquiv.ofBijective F.induced ⟨H.leftInverse.injective, K.leftInverse.surjective⟩

end Retracts

/-- The cellular torus model for a cut in block degree r. -/
def torus (r : ℕ) : Chain where
  C₂ := Coeff
  C₁ := Torus.Pair
  C₀ := Coeff
  d₂ := Torus.d₂ t (s r)
  d₁ := Torus.d₁ t (s r)
  sq := (Torus.exactness (s r) Torus.meridian).apply_apply_eq_zero

/-- A comparison from an actual surface complex to the cellular model.
Only one of the two homotopies is needed. -/
structure TorusModel (r : ℕ) (A : Chain) where
  project : Map A (torus r)
  lift : Map (torus r) A
  retracts : Retracts project lift

namespace TorusModel

variable {r : ℕ} {A : Chain} (T : TorusModel r A)

include T in
theorem onto : Function.Surjective A.d₁ :=
  T.retracts.onto (Torus.onto _ Torus.meridian)

include T in
theorem exact : Function.Exact A.d₂ A.d₁ :=
  T.retracts.exact (Torus.exactness _ Torus.meridian)

def split {D : Cells} {U V : D.Part} (P : TorusModel r (U.inter V).complex) :
    (U.union V).H₁ ≃ₗ[Coeff] U.H₁ × V.H₁ :=
  (U.cutEquiv V P.onto P.exact).symm

end TorusModel

def peel (M : Type) [AddCommGroup M] [Module Coeff M] (i : ℕ) :
    (Fin (i+1) → M) ≃ₗ[Coeff] M × (Fin i → M) :=
  (Fin.consEquiv (fun _ : Fin (i+1) => M)).symm.toLinearEquiv ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- Collect the isomorphisms obtained from successive cuts, with the final
interior appearing once at the right. -/
def collect (M : Type) [AddCommGroup M] [Module Coeff M] {i : ℕ}
    (T : Fin (i+1) → Chain)
    (e : ∀ j : Fin i, (T j.castSucc).H₁ ≃ₗ[Coeff] M × (T j.succ).H₁) :
    (T 0).H₁ ≃ₗ[Coeff] (Fin i → M) × (T (Fin.last i)).H₁ := by
  induction i with
  | zero =>
    exact LinearEquiv.uniqueProd.symm
  | succ i ih =>
    let h := ih (fun j => T j.succ) (fun j => e j.succ)
    exact (e 0).trans (((LinearEquiv.refl _ _).prodCongr h).trans
      ((LinearEquiv.prodAssoc _ _ _ _).symm.trans
        ((peel M i).symm.prodCongr (LinearEquiv.refl _ _))))

/-- Data at the i+1 cutting surfaces surrounding i regions. Every region and
tail is a genuine subcomplex in a common family of completed cells. -/
structure BlockCut (i r n : ℕ) where
  D : Cells
  σ : Equiv.Perm (Fin r)
  reverse : Bool
  outside : D.Part
  tail : Fin (i+1) → D.Part
  layer : Fin i → D.Part
  decomposition : ∀ j, tail j.castSucc = (layer j).union (tail j.succ)
  first : TorusModel r (outside.inter (tail 0)).complex
  cuts : ∀ j, TorusModel r ((layer j).inter (tail j.succ)).complex
  region : ∀ j, (layer j).H₁ ≃ₗ[Coeff] Piece σ reverse
  total : (outside.union (tail 0)).H₁ ≃ₗ[Coeff] Vec n

namespace BlockCut

variable {i r n : ℕ} (B : BlockCut i r n)

abbrev model := Piece B.σ B.reverse

abbrev ends := B.outside.H₁ × (B.tail (Fin.last i)).H₁

def cut (j : Fin i) :
    (B.tail j.castSucc).H₁ ≃ₗ[Coeff] B.model × (B.tail j.succ).H₁ := by
  rw [B.decomposition]
  exact (B.cuts j).split.trans ((B.region j).prodCongr (LinearEquiv.refl _ _))

def split :
    Vec n ≃ₗ[Coeff] (Fin i → B.model) × B.ends := by
  let e := collect B.model (fun j => (B.tail j).complex) B.cut
  let h := (B.total.symm.trans B.first.split).trans ((LinearEquiv.refl _ _).prodCongr e)
  exact h.trans ((LinearEquiv.prodAssoc _ _ _ _).symm.trans
    (((LinearEquiv.prodComm _ _ _).prodCongr (LinearEquiv.refl _ _)).trans
      (LinearEquiv.prodAssoc _ _ _ _)))

/-- Finiteness of the end pieces follows from the splitting. -/
theorem finite_ends : Module.Finite Coeff B.ends := by
  let : Module.Finite Coeff ((Fin i → B.model) × B.ends) := Module.Finite.equiv B.split
  exact Module.Finite.of_surjective (LinearMap.snd Coeff (Fin i → B.model) B.ends)
    LinearMap.snd_surjective

def block : Block i r n := by
  let : Module.Finite Coeff B.ends := B.finite_ends
  let e := (finBasis Coeff B.ends).equivFun
  let g := ((LinearEquiv.refl Coeff (Fin i → B.model)).prodCongr e.symm).trans B.split.symm
  refine ⟨B.σ, B.reverse, finrank Coeff B.ends, 0, g.toLinearMap, ?_⟩
  intro x
  change g x = 0 ↔ x ∈ Set.range (0 : (Fin (i+1) → Torus.H₁ t (s r)) →ₗ[Coeff]
    ((Fin i → B.model) × Vec (finrank Coeff B.ends)))
  constructor
  · intro hx
    exact ⟨0, (g.injective (hx.trans (map_zero g).symm)).symm⟩
  · rintro ⟨_,rfl⟩
    exact map_zero g

end BlockCut

end
end WildKnot.MV
