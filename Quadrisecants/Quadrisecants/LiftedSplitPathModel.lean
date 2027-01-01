import Quadrisecants.LiftedSplitFineness

/-!
# Finite cubical realizations from continuous based loops

Only the labels of individual loops must eventually be correct.
The equations comparing products and the two inclusions are obtained
from ordinary endpoint-preserving homotopies.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set Filter unitInterval
noncomputable section

universe u
variable {Γ G J S : Type u} [Group Γ] [Group G] [Group J] [Group S]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
  {U V : Set Space}

structure PathModel (φ : G →* Γ) (ψ : J →* Γ) (i : S →* G) (j : S →* J)
    (U V : Set Space) where
  x : Space
  seam : S → Path x x
  left : G → Path x x
  right : J → Path x x
  compareLeft : ∀ s, Deformation U (seam s) (left (i s))
  compareRight : ∀ s, Deformation V (seam s) (right (j s))
  productLeft : ∀ g h, Deformation U (left (g*h)) ((left g).trans (left h))
  productRight : ∀ g h, Deformation V (right (g*h)) ((right g).trans (right h))
  τ : ℕ → Edge → Γ
  κ : ℕ → Edge → S
  flat : ∀ n f, faceCell n f ⊆ U ∪ V → Square (τ n) f
  overlap : ∀ n f, faceCell n f ⊆ U ∩ V → Square (κ n) f
  compatible : ∀ n e, edgeCell n e ⊆ U ∩ V → τ n e = φ (i (κ n e))
  seamValue : ∀ s, ∀ᶠ n in atTop, Matched (τ n) (φ.comp i) (κ n) (trace n (seam s)) ∧
    FreeGroup.lift (κ n) (trace n (seam s)) = s
  leftValue : ∀ g, ∀ᶠ n in atTop, FreeGroup.lift (τ n) (trace n (left g)) = φ g
  rightValue : ∀ g, ∀ᶠ n in atTop, FreeGroup.lift (τ n) (trace n (right g)) = ψ g

theorem PathModel.fine (P : PathModel φ ψ i j U V) (ou : IsOpen U) (ov : IsOpen V)
    (ex : Exhausts (U ∪ V)) : ArbitrarilyFine φ ψ i j U V := by
  intro X Y Z
  let A := ((↥X ⊕ ↥Y) ⊕ (↥X ⊕ ↥Z))
  let side : A → Set Space := Sum.elim (fun _ => U) (fun _ => V)
  let F : A → C(I × I, Space) := Sum.elim
    (Sum.elim (fun s => (P.compareLeft s.val).F)
      (fun p => (P.productLeft p.val.1 p.val.2).F))
    (Sum.elim (fun s => (P.compareRight s.val).F)
      (fun p => (P.productRight p.val.1 p.val.2).F))
  have inside (a : A) (z) : F a z ∈ side a := by
    rcases a with (s|p)|(s|p)
    · exact (P.compareLeft s.val).stays z
    · exact (P.productLeft p.val.1 p.val.2).stays z
    · exact (P.compareRight s.val).stays z
    · exact (P.productRight p.val.1 p.val.2).stays z
  obtain ⟨K,hk,pc,sub,good⟩ := common_mesh ex side
    (by rintro (_|_); exact ou; exact ov)
    (by rintro (_|_); exact subset_union_left; exact subset_union_right) F inside
  refine ⟨K,hk,pc,sub,fun N => ?_⟩
  have sx := Filter.eventually_all.mpr (fun s : X => P.seamValue s.val)
  have sy := Filter.eventually_all.mpr (fun p : Y => P.leftValue p.val.1)
  have sz := Filter.eventually_all.mpr (fun p : Z => P.rightValue p.val.1)
  obtain ⟨n,hn,h,hx,hy,hz⟩ :=
    ((eventually_ge_atTop N).and (good.and (sx.and (sy.and sz)))).exists
  let L := labels (K := K) (φ.comp i) (P.τ n) (P.κ n) (fun f hf => P.flat n f (hf.trans sub))
    (P.overlap n) (P.compatible n)
  refine ⟨n,hn,L,⟨⟨fun s => trace n (P.seam s), fun g => trace n (P.left g),
    fun g => trace n (P.right g), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact fun s hs => (hx ⟨s,hs⟩).1
  · exact fun s hs => (hx ⟨s,hs⟩).2
  · exact fun s hs => (P.compareLeft s).moves (h (.inl (.inl ⟨s,hs⟩)))
  · exact fun s hs => (P.compareRight s).moves (h (.inr (.inl ⟨s,hs⟩)))
  · exact fun p hp => hy ⟨p,hp⟩
  · exact fun p hp => hz ⟨p,hp⟩
  · exact fun p hp => (P.productLeft p.1 p.2).product (h (.inl (.inr ⟨p,hp⟩)))
  · exact fun p hp => (P.productRight p.1 p.2).product (h (.inr (.inr ⟨p,hp⟩)))

theorem PathModel.realize (P : PathModel φ ψ i j U V) (ou : IsOpen U) (ov : IsOpen V)
    (ex : Exhausts (U ∪ V)) (X Y Z) : Nonempty (Realization φ ψ i j X Y Z) :=
  (P.fine ou ov ex).realization ou ov X Y Z

end
end Quadrisecants.LiftedSplit.Grid.Twist
