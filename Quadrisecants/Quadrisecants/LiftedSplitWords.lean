import Quadrisecants.LiftedSplitTwist
import Quadrisecants.LiftedSplitFinite

/-!
# Edge words and square moves

The free group accounts for cancellation of backtracking edges.
An interchange of the two sides of an oriented square is recorded by
a single face boundary. Such interchanges can be performed in arbitrary
word contexts, including inside a reversed subpath.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Finsupp
noncomputable section

abbrev Word := FreeGroup Edge

def cornerPath (a b : Axis) (p : Cube) : Word :=
  FreeGroup.of (a,p) * FreeGroup.of (b,tip (a,p))

def first (f : Face) := cornerPath f.1.prev f.1.next f.2
def second (f : Face) := cornerPath f.1.next f.1.prev f.2

inductive Moves (U : Set Face) : Word → Word → Prop
  | refl (w) : Moves U w w
  | symm {v w} : Moves U v w → Moves U w v
  | trans {v w z} : Moves U v w → Moves U w z → Moves U v z
  | mul {v w a b} : Moves U v w → Moves U a b → Moves U (v*a) (w*b)
  | inv {v w} : Moves U v w → Moves U v⁻¹ w⁻¹
  | square (f) (hf : f ∈ U) : Moves U (first f) (second f)

theorem Moves.eval {H : Type*} [Group H] {U : Set Face} {v w : Word}
    (h : Moves U v w) (F : Word →* H) (sq : ∀ f ∈ U, F (first f) = F (second f)) :
    F v = F w := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ e f => exact e.trans f
  | mul _ _ e f => rw [map_mul, map_mul, e, f]
  | inv _ e => rw [map_inv, map_inv, e]
  | square f hf => exact sq f hf

universe u
variable {Γ S : Type u} [Group Γ] [Group S] (τ : Edge → Γ)
local notation "Λ" => MonoidAlgebra ℚ Γ
local notation "ι" => (MonoidAlgebra.of ℚ Γ)

def record : Word →* Extension ι (Edge →₀ Λ) :=
  FreeGroup.lift fun e => ⟨τ e, Finsupp.single e 1⟩

def chain (w : Word) : Edge →₀ Λ := (record τ w).shift

theorem endpoint (w : Word) : (record τ w).group = FreeGroup.lift τ w := by
  have e : (fstHom Γ (Edge →₀ Λ)).comp (record τ) = FreeGroup.lift τ := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply, record, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun e w

theorem chain_mul (v w : Word) :
    chain τ (v*w) = chain τ v + ι (FreeGroup.lift τ v) • chain τ w := by
  rw [chain, map_mul, ← endpoint]
  rfl

theorem chain_edge (e : Edge) : chain τ (FreeGroup.of e) = single e 1 := by
  rw [chain, record, FreeGroup.lift_apply_of]

theorem chain_rim (f : Face) :
    chain τ (first f) - chain τ (second f) = rim τ f := by
  simp only [first, second, cornerPath, chain_mul, chain_edge, FreeGroup.lift_apply_of,
    smul_single, smul_eq_mul, mul_one, rim, weight]
  abel

theorem bounds_of_moves {U : Set Face} {v w : Word} (h : Moves U v w)
    (flat : ∀ f ∈ U, FreeGroup.lift τ (first f) = FreeGroup.lift τ (second f))
    (B : Submodule Λ (Edge →₀ Λ)) (hb : ∀ f ∈ U, rim τ f ∈ B) :
    chain τ v - chain τ w ∈ B := by
  let F := (Extension.project ι B.mkQ).comp (record τ)
  have sq (f) (hf : f ∈ U) : F (first f) = F (second f) := by
    apply Extension.ext
    · exact (endpoint τ _).trans ((flat f hf).trans (endpoint τ _).symm)
    · change B.mkQ (chain τ (first f)) = B.mkQ (chain τ (second f))
      rw [← sub_eq_zero, ← map_sub, chain_rim, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact hb f hf
  have eq : B.mkQ (chain τ v) = B.mkQ (chain τ w) :=
    congrArg Extension.shift (h.eval F sq)
  rwa [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at eq

open CutLabels Projective

def reads (ω : S →* Γ) (κ : Edge → S) :
    (Edge →₀ Λ) →ₗ[Λ] PG (rho ω) := linearCombination Λ fun e => Projective.d (rho ω) (κ e)

/-- Matching of the two label systems is only required on the edges
traversed by the given word. -/
def Matched (ω : S →* Γ) (κ : Edge → S) (w : Word) : Prop :=
  w ∈ Subgroup.closure (FreeGroup.of '' {e | τ e = ω (κ e)})

theorem reads_chain {ω : S →* Γ} {κ : Edge → S} {w : Word}
    (matchW : Matched τ ω κ w) :
    reads ω κ (chain τ w) = Projective.d (rho ω) (FreeGroup.lift κ w) := by
  let F := (Extension.project ι (reads ω κ)).comp (record τ)
  let H := (graphOver (crossed_d (rho ω))).comp (FreeGroup.lift κ)
  suffices h : F w = H w from congrArg Extension.shift h
  induction matchW using Subgroup.closure_induction with
  | mem v hv =>
    obtain ⟨e,he,rfl⟩ := hv
    unfold F H
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, record, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of]
    apply Extension.ext he
    change reads ω κ (single e 1) = _
    rw [reads, linearCombination_single, one_smul]
    rfl
  | one => rw [map_one, map_one]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
  | inv x _ hx => rw [map_inv, map_inv, hx]

theorem reads_rim {ω : S →* Γ} {κ : Edge → S} {f : Face}
    (left : Matched τ ω κ (first f)) (right : Matched τ ω κ (second f))
    (eq : FreeGroup.lift κ (first f) = FreeGroup.lift κ (second f)) :
    reads ω κ (rim τ f) = 0 := by
  rw [← chain_rim, map_sub, reads_chain τ left, reads_chain τ right, eq, sub_self]

end
end Quadrisecants.LiftedSplit.Grid.Twist
