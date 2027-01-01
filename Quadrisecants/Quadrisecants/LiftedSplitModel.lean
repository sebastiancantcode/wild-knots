import Quadrisecants.LiftedSplitWords
import Quadrisecants.LiftedSplitTwistCut

/-!
# Kernel periods from finite lists of square moves

Everything in the input model is combinatorial. Chains and their
relations are produced from edge words and deck labels.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Finsupp CutLabels SupportDrop
noncomputable section

universe u
variable {Γ G J S : Type u} [Group Γ] [Group G] [Group J] [Group S]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
local notation "Λ" => MonoidAlgebra ℚ Γ

def Square (τ : Edge → Γ) (f : Face) : Prop :=
  FreeGroup.lift τ (first f) = FreeGroup.lift τ (second f)

theorem flat_of_squares {τ : Edge → Γ} {K : Region} (hs : ∀ f ∈ K.faces, Square τ f)
    (p : Cube) (hp : p ∈ K.cubes) : Flat τ p := by
  have h (a : Axis) :
      τ (a.prev,p) * τ (a.next,tip (a.prev,p)) =
        τ (a.next,p) * τ (a.prev,tip (a.next,p)) := by
    have e := hs (a,p) (K.sides _ (Or.inl hp))
    simpa only [Square, first, second, cornerPath, map_mul, FreeGroup.lift_apply_of] using e
  intro a b
  cases a <;> cases b
  · rfl
  · exact (h .z).symm
  · exact h .y
  · exact h .z
  · rfl
  · exact (h .x).symm
  · exact (h .y).symm
  · exact h .x
  · rfl

def faceSet (K : Region) (U : Set K.faces) : Set Face := Subtype.val '' U

def bounds (τ : Edge → Γ) (K : Region) (U : Set K.faces) :
    Submodule Λ (Edge →₀ Λ) := (Finsupp.supported Λ Λ U).map (faceMap τ K)

theorem bounds_moves {τ : Edge → Γ} {K : Region} (hs : ∀ f ∈ K.faces, Square τ f)
    {U : Set K.faces} {v w : Word} (h : Moves (faceSet K U) v w) :
    chain τ v - chain τ w ∈ bounds τ K U := by
  apply bounds_of_moves τ h
  · rintro _ ⟨f,_,rfl⟩
    exact hs _ f.property
  · rintro _ ⟨f,hf,rfl⟩
    refine ⟨single f 1, ?_, faceMap_single τ K f⟩
    rw [Finsupp.supported_eq_span_single]
    exact Submodule.subset_span ⟨f,hf,rfl⟩

def chains (τ : Edge → Γ) (w : G → Word) :
    (G →₀ Λ) →ₗ[Λ] Edge →₀ Λ := Finsupp.linearCombination Λ fun g => chain τ (w g)

omit [Group G] in
theorem chains_single (τ : Edge → Γ) (w : G → Word) (g : G) :
    chains τ w (single g 1) = chain τ (w g) := by
  rw [chains, linearCombination_single, one_smul]

theorem triangle {τ : Edge → Γ} {K : Region} (hs : ∀ f ∈ K.faces, Square τ f)
    {U : Set K.faces} (φ : G →* Γ) (w : G → Word) (p : G × G)
    (he : FreeGroup.lift τ (w p.1) = φ p.1)
    (h : Moves (faceSet K U) (w (p.1 * p.2)) (w p.1 * w p.2)) :
    chains τ w (Projective.relation (rho φ) p) ∈ bounds τ K U := by
  have e := bounds_moves hs h
  rw [chain_mul, he] at e
  rw [Projective.relation, map_sub, map_add, map_smul, chains_single, chains_single,
    chains_single]
  exact e

structure Labels (ω : S →* Γ) (K : Region) (I O : Set K.faces) where
  τ : Edge → Γ
  κ : Edge → S
  flat : ∀ f ∈ K.faces, Square τ f
  overlap : ∀ f ∈ I ∩ O, Square κ f.val ∧
    Matched τ ω κ (first f.val) ∧ Matched τ ω κ (second f.val)

structure Words (φ : G →* Γ) (ψ : J →* Γ) (i : S →* G) (j : S →* J)
    (X : Finset S) (Y : Finset (G × G)) (Z : Finset (J × J))
    (K : Region) (I O : Set K.faces) (L : Labels (φ.comp i) K I O) where
  seam : S → Word
  left : G → Word
  right : J → Word
  compatible : ∀ s ∈ X, Matched L.τ (φ.comp i) L.κ (seam s)
  read : ∀ s ∈ X, FreeGroup.lift L.κ (seam s) = s
  compareLeft : ∀ s ∈ X, Moves (faceSet K I) (seam s) (left (i s))
  compareRight : ∀ s ∈ X, Moves (faceSet K O) (seam s) (right (j s))
  deckLeft : ∀ p ∈ Y, FreeGroup.lift L.τ (left p.1) = φ p.1
  deckRight : ∀ p ∈ Z, FreeGroup.lift L.τ (right p.1) = ψ p.1
  productLeft : ∀ p ∈ Y, Moves (faceSet K I) (left (p.1 * p.2)) (left p.1 * left p.2)
  productRight : ∀ p ∈ Z, Moves (faceSet K O) (right (p.1 * p.2)) (right p.1 * right p.2)

variable {X : Finset S} {Y : Finset (G × G)} {Z : Finset (J × J)}
  {K : Region} {I O : Set K.faces} {L : Labels (φ.comp i) K I O}

def Words.realize [Finite K.cubes] (conn : ConnectedOutside (faces K) (cubes K))
    (split : ∀ c, OnSide K c I ∨ OnSide K c O)
    (W : Words φ ψ i j X Y Z K I O L) : Realization φ ψ i j X Y Z where
  P := cut L.τ K (flat_of_squares L.flat) conn I O split (reads (φ.comp i) L.κ)
    (fun f hf => reads_rim L.τ (L.overlap f hf).2.1 (L.overlap f hf).2.2 (L.overlap f hf).1)
  seam := chains L.τ W.seam
  left := chains L.τ W.left
  right := chains L.τ W.right
  read s hs := by
    change reads (φ.comp i) L.κ (chains L.τ W.seam (single s 1)) = _
    rw [chains_single, reads_chain L.τ (W.compatible s hs), W.read s hs]
  compareLeft s hs := by
    change chains L.τ W.seam (single s 1) - chains L.τ W.left (single (i s) 1) ∈ bounds L.τ K I
    rw [chains_single, chains_single]
    exact bounds_moves L.flat (W.compareLeft s hs)
  compareRight s hs := by
    change chains L.τ W.seam (single s 1) - chains L.τ W.right (single (j s) 1) ∈ bounds L.τ K O
    rw [chains_single, chains_single]
    exact bounds_moves L.flat (W.compareRight s hs)
  trianglesLeft p hp := triangle L.flat φ W.left p (W.deckLeft p hp) (W.productLeft p hp)
  trianglesRight p hp := triangle L.flat ψ W.right p (W.deckRight p hp) (W.productRight p hp)

end
end Quadrisecants.LiftedSplit.Grid.Twist
