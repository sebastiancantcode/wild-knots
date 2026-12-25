module

public import WildKnot.Nested
public import WildKnot.Cover
public import WildKnot.Torus

@[expose] public section

/-!
# A conditional reduction of the existence question

All assumptions are parameters. In particular we do not assert that a geometric
realization of the input data has been constructed. A parametrization-independent
version of the conclusion is included.
-/

open TauCeti Topology

namespace WildKnot

noncomputable section

def signed (reverse : Bool) (x : Coeff) : Coeff := if reverse then x⁻¹ else x

abbrev Piece {r : ℕ} (σ : Equiv.Perm (Fin r)) (reverse : Bool) :=
  Cover.H₁ σ (signed reverse t) (signed reverse (s 1))

/-- One exact segment at the cut tori of a block, after the proposed geometric
identifications. The sheets and orientation are allowed to depend on the block.
The two end pieces are put into one residual summand. -/
structure Block (i r n : ℕ) where
  σ : Equiv.Perm (Fin r)
  reverse : Bool
  residual : ℕ
  cut : (Fin (i+1) → Torus.H₁ t (s r)) →ₗ[Coeff] ((Fin i → Piece σ reverse) × Vec residual)
  glue : ((Fin i → Piece σ reverse) × Vec residual) →ₗ[Coeff] Vec n
  exactness : Function.Exact cut glue

theorem Block.classes {i r n : ℕ} (B : Block i r n) (hr : 0 < r) :
    ∃ f : Vec i →ₗ[Coeff] Vec n, Function.Injective f := by
  have nt (b : Bool) : Nontrivial (Piece B.σ b) := by
    cases b
    · exact (Cover.both B.σ hr).1
    · exact (Cover.both B.σ hr).2
  let : Nontrivial (Piece B.σ B.reverse) := nt _
  let : Subsingleton (Torus.H₁ t (s r)) := Torus.acyclic _ Torus.meridian
  have inj : Function.Injective B.glue := by
    intro x y h
    obtain ⟨u,hu⟩ := (B.exactness (x-y)).mp (by rw [map_sub,h,sub_self])
    rw [Subsingleton.elim u 0, map_zero] at hu
    exact sub_eq_zero.mp hu.symm
  obtain ⟨p,hp⟩ := exists_ne (0 : Piece B.σ B.reverse)
  let f : Vec i →ₗ[Coeff] (Fin i → Piece B.σ B.reverse) :=
    LinearMap.pi fun j => (LinearMap.proj j : Vec i →ₗ[Coeff] Coeff).smulRight p
  refine ⟨B.glue.comp (f.prod 0), inj.comp ?_⟩
  intro x y h
  funext j
  exact smul_left_injective Coeff hp (congrFun (congrArg Prod.fst h) j)

/-- For each parametrization of the round image, take an axis for which the
exterior homology is identified with the torus presentation. -/
def RoundModel {A : Type*} (D : AxisData A) : Prop :=
  ∀ L : Curves, IsEmbedding L → Set.range L = Set.range roundCircle →
    ∃ p, D.valid L p ∧ ∀ r,
      Nonempty (Vec (D.n L p r) ≃ₗ[Coeff] Torus.H₁ t (s (r+1)))

theorem RoundModel.zero {A : Type*} {D : AxisData A} (std : RoundModel D)
    {L : Curves} (he : IsEmbedding L) (hr : Set.range L = Set.range roundCircle) :
    ∃ p, D.valid L p ∧ ∀ r, D.n L p r = 0 := by
  obtain ⟨p,hp,eq⟩ := std L he hr
  refine ⟨p,hp,fun r => ?_⟩
  obtain ⟨e⟩ := eq r
  let : Subsingleton (Torus.H₁ t (s (r+1))) := Torus.acyclic _ Torus.meridian
  by_contra hn
  have h : (fun _ : Fin (D.n L p r) => (1 : Coeff)) = 0 :=
    e.injective (Subsingleton.elim _ _)
  exact one_ne_zero (congrFun h ⟨0,Nat.pos_of_ne_zero hn⟩)

/-- Neither the moving parametrization nor the choice of endpoint on the round
image is fixed. The map at each time must be an embedding. -/
def ImageGoal : Prop := ∃ K : Curves, IsEmbedding K ∧
  ∀ L : Curves, Set.range L = Set.range roundCircle → ¬ Isotopic K L

theorem ImageGoal.goal (h : ImageGoal) : Goal := by
  obtain ⟨K,he,hn⟩ := h
  exact ⟨K,he,hn roundCircle rfl⟩

variable {S A : Type*} (G : Scheme S) (D : AxisData A) (axis : A)

/-- The inputs relating the abstract sequence and the nested construction.
The degree r of a positive block is represented by the natural index r-1. -/
structure Realization : Prop where
  valid : ∀ u (K : Curves), IsEmbedding K → G.Branch u K → D.valid K axis
  blocks : ∀ u (K : Curves), IsEmbedding K → G.Branch u K → ∀ i : ℕ,
    Nonempty (Block (i+1) (G.degree (u (i+1))) (D.n K axis (G.degree (u (i+1)) - 1)))
  standard : RoundModel D

theorem reduction_image (R : Realization G D axis) : ImageGoal := by
  obtain ⟨u,K,he,hb⟩ := G.exists_branch
  refine ⟨K,he,?_⟩
  intro L hr hiso
  obtain ⟨p,hp,hz⟩ := R.standard.zero hiso.isEmbedding_right hr
  have bound : ∃ b, ∀ r, D.n L p r ≤ b := ⟨0,fun r => (hz r).le⟩
  refine D.not_isotopic (R.valid u K he hb) hp ?_ bound hiso
  intro i
  cases i with
  | zero => exact ⟨0,0,fun _ _ _ => Subsingleton.elim _ _⟩
  | succ i =>
    have hd : 0 < G.degree (u (i+1)) :=
      lt_of_le_of_lt (Nat.zero_le _) (hb.degrees (Nat.lt_succ_self i))
    obtain ⟨B⟩ := R.blocks u K he hb i
    exact ⟨_,B.classes hd⟩

/-- Conditional result. Constructing G, D, axis and R is still open in this project. -/
theorem reduction (R : Realization G D axis) : Goal :=
  (reduction_image G D axis R).goal

end
end WildKnot
