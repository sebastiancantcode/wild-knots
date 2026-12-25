module

public import WildKnot.Integration

@[expose] public section

/-!
# A lower bound using only injectivity at the cuts

One nonzero class per layer suffices. Degree-zero homology of the cutting
surfaces never enters the argument. We use only one direction of each
comparison and allow different coefficient conventions on different layers.
-/

namespace WildKnot
open Module Chains
noncomputable section

namespace MV
/-- Maps and a single homotopy that embed the first homology of A into B. -/
structure Into (A B : Chain) where
  forward : Map A B
  backward : Map B A
  homotopy : Retracts forward backward

namespace Into
variable {A B : Chain} (h : Into A B)
include h

theorem injective : Function.Injective h.forward.induced := h.homotopy.leftInverse.injective

theorem nonzero (hn : Nontrivial A.H₁) : Nontrivial B.H₁ :=
  h.injective.nontrivial

theorem trivial (hz : Subsingleton B.H₁) : Subsingleton A.H₁ :=
  ⟨fun _ _ => h.injective (hz.elim _ _)⟩

end Into

/-- An arbitrary parametrized torus and the comparison at a cutting surface. -/
structure CutSurface (A : Chain) where
  X : Type
  [top : TopologicalSpace X]
  torus : Surface.System X
  compare : Into A torus.singular

attribute [local instance] CutSurface.top

theorem CutSurface.zero {A : Chain} (T : CutSurface A) : Subsingleton A.H₁ :=
  T.compare.trivial T.torus.vanish

theorem injection {D : Cells} (U V : D.Part) (hz : Subsingleton (U.inter V).H₁) :
    Function.Injective (U.gluingMap V) := by
  intro x y h
  obtain ⟨z,hz'⟩ := (U.exactness V (x-y)).mp (by rw [map_sub,h,sub_self])
  rw [hz.elim z 0,map_zero] at hz'
  exact sub_eq_zero.mp hz'.symm

/-- Add a nonzero class to each stage, starting at the innermost tail. -/
theorem independent {i : ℕ} (T : Fin (i+1) → Chain)
    (add : ∀ j : Fin i, ∃ f : (Coeff × (T j.succ).H₁) →ₗ[Coeff] (T j.castSucc).H₁,
      Function.Injective f) :
    ∃ f : Vec i →ₗ[Coeff] (T 0).H₁, Function.Injective f := by
  induction i with
  | zero => exact ⟨0, fun _ _ _ => Subsingleton.elim _ _⟩
  | succ i ih =>
    obtain ⟨f,hf⟩ := ih (fun j => T j.succ) (fun j => add j.succ)
    obtain ⟨g,hg⟩ := add 0
    let m := LinearMap.prodMap (LinearMap.id (R := Coeff) (M := Coeff)) f
    have hm : Function.Injective m := by
      intro x y h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext h₁ (hf h₂)
    exact ⟨g.comp (m.comp (peel Coeff i).toLinearMap),hg.comp (hm.comp (peel Coeff i).injective)⟩

/-- The finite block can use its own completed cells, provided the result
maps into the total theory with a homotopy left inverse. -/
structure LayerCut (A : Chain) (i : ℕ) where
  D : Cells
  outside : D.Part
  tail : Fin (i+1) → D.Part
  layer : Fin i → D.Part
  decomposition : ∀ j, tail j.castSucc = (layer j).union (tail j.succ)
  first : CutSurface (outside.inter (tail 0)).complex
  cuts : ∀ j, CutSurface ((layer j).inter (tail j.succ)).complex
  total : Into (outside.union (tail 0)).complex A

namespace LayerCut
variable {A : Chain} {i : ℕ} (B : LayerCut A i)

theorem step (j : Fin i) (hn : Nontrivial (B.layer j).H₁) :
    ∃ f : (Coeff × (B.tail j.succ).H₁) →ₗ[Coeff] (B.tail j.castSucc).H₁,
      Function.Injective f := by
  rw [B.decomposition]
  obtain ⟨x,hx⟩ := exists_ne (0 : (B.layer j).H₁)
  let φ : Coeff →ₗ[Coeff] (B.layer j).H₁ := LinearMap.id.smulRight x
  let m := LinearMap.prodMap φ (LinearMap.id (R := Coeff) (M := (B.tail j.succ).H₁))
  refine ⟨((B.layer j).gluingMap (B.tail j.succ)).comp m,
    (injection _ _ (B.cuts j).zero).comp ?_⟩
  intro u v h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext (smul_left_injective Coeff hx h₁) h₂

theorem classes (hn : ∀ j, Nontrivial (B.layer j).H₁) :
    ∃ f : Vec i →ₗ[Coeff] A.H₁, Function.Injective f := by
  obtain ⟨f,hf⟩ := independent (fun j => (B.tail j).complex) (fun j => B.step j (hn j))
  let m := (B.outside.gluingMap (B.tail 0)).comp
    ((0 : Vec i →ₗ[Coeff] B.outside.H₁).prod f)
  exact ⟨B.total.forward.induced.comp m,B.total.injective.comp
    ((injection _ _ B.first.zero).comp fun _ _ h => hf (congrArg Prod.snd h))⟩

theorem lower [Module.Finite Coeff A.H₁] (hn : ∀ j, Nontrivial (B.layer j).H₁) :
    i ≤ finrank Coeff A.H₁ := by
  obtain ⟨f,hf⟩ := B.classes hn
  exact block_lower_bound i f hf

end LayerCut
end MV
end
end WildKnot
