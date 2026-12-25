module

public import WildKnot.CutHeight
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# Relative homology of a cut, via one proper line

There is no need to analyze the one-point compactification of all components.
For the positive component A and its complement B in the trace, set
V = U_b ∖ A and W = U_b ∖ B. Then Uₐ ⊆ W. A relative cycle x above a
bounds modulo the side in V by the single-line hypothesis. Its absolute part
also bounds in Uₐ. The difference of the two fillings is a small cycle in
the open cover V,W of U_b. Subdivision gives a small filling of this cycle,
which lets us move the first filling into the intersection V ∩ W.

This argument takes place before completion. It still requires the usual
finite-chain subdivision data, acyclicity of the unpunctured upper half-spaces,
and the relative calculation for the complement of one properly embedded line.
-/

open Set

namespace WildKnot.Cut
noncomputable section

/-- Finite chains on a space X, with support subgroups for subsets.
C (j+1) has geometric degree j. The term C 0 allows augmentation. -/
structure Supported (X : Type*) where
  C : ℕ → Type
  [add : ∀ n, AddCommGroup (C n)]
  d : ∀ n, C (n+1) →+ C n
  sq : ∀ n x, d n (d (n+1) x) = 0
  onSet : ∀ n, Set X → AddSubgroup (C n)
  mono : ∀ n, Monotone (onSet n)
  inter : ∀ n A B, onSet n (A ∩ B) = onSet n A ⊓ onSet n B
  boundary : ∀ n A x, x ∈ onSet (n+1) A → d n x ∈ onSet n A

attribute [instance] Supported.add

namespace Supported
variable {X : Type*} (D : Supported X)

/-- The subgroup of chains small for a two-set cover. -/
abbrev small (n : ℕ) (V W : Set X) := D.onSet n V ⊔ D.onSet n W

def AcyclicAt (n : ℕ) (A : Set X) : Prop :=
  ∀ x ∈ D.onSet (n+1) A, D.d n x = 0 → ∃ p ∈ D.onSet (n+2) A, D.d (n+1) p = x

/-- The inclusion of the first pair in the second kills relative homology
in geometric degree n, expressed directly by finite fillings. -/
def Kills (n : ℕ) (A S B T : Set X) : Prop :=
  ∀ x ∈ D.onSet (n+1) A, D.d n x ∈ D.onSet n S →
    ∃ p ∈ D.onSet (n+2) B, x - D.d (n+1) p ∈ D.onSet (n+1) T

variable [TopologicalSpace X]

/-- The chain homotopy between subdivision and the identity preserves supports.
The number of iterations needed to become small may depend on the chain. -/
structure Subdivision where
  subdivide : ∀ n, D.C n →+ D.C n
  H : ∀ n, D.C n →+ D.C (n+1)
  homotopy : ∀ n x, D.d (n+1) (H (n+1) x) + H n (D.d n x) = x - subdivide (n+1) x
  support : ∀ n A x, x ∈ D.onSet n A → H n x ∈ D.onSet (n+1) A
  shrink : ∀ n V W, IsOpen V → IsOpen W → ∀ x ∈ D.onSet n (V ∪ W),
    ∃ k : ℕ, (subdivide n)^[k] x ∈ D.small n V W

variable {D}
namespace Subdivision
variable (P : D.Subdivision) {V W : Set X} {n : ℕ}

theorem small_H {x : D.C n} (hx : x ∈ D.small n V W) :
    P.H n x ∈ D.small (n+1) V W := by
  obtain ⟨v,hv,w,hw,rfl⟩ := AddSubgroup.mem_sup.mp hx
  rw [map_add]
  exact AddSubgroup.mem_sup.mpr ⟨_,P.support _ V _ hv,_,P.support _ W _ hw,rfl⟩

/-- The boundary of a subdivided filling differs by the boundary of a
correction that is itself small whenever the original boundary is small. -/
theorem correction (y : D.C (n+2)) :
    D.d (n+1) (P.H (n+1) (D.d (n+1) y)) =
      D.d (n+1) y - D.d (n+1) (P.subdivide (n+2) y) := by
  have e := congrArg (D.d (n+1)) (P.homotopy (n+1) y)
  rwa [map_add, D.sq, zero_add, map_sub] at e

theorem small_fill_aux (k : ℕ) (y : D.C (n+2))
    (hy : D.d (n+1) y ∈ D.small (n+1) V W)
    (hs : (P.subdivide (n+2))^[k] y ∈ D.small (n+2) V W) :
    ∃ p ∈ D.small (n+2) V W, D.d (n+1) p = D.d (n+1) y := by
  induction k generalizing y with
  | zero => exact ⟨y,hs,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at hs
    have ht := P.small_H hy
    have h : D.d (n+1) (P.H (n+1) (D.d (n+1) y)) ∈ D.small (n+1) V W := by
      obtain ⟨v,hv,w,hw,e⟩ := AddSubgroup.mem_sup.mp ht
      rw [← e, map_add]
      exact AddSubgroup.mem_sup.mpr ⟨_,D.boundary _ _ _ hv,_,D.boundary _ _ _ hw,rfl⟩
    rw [P.correction] at h
    have h' := (D.small _ _ _).sub_mem hy h
    rw [sub_sub_cancel] at h'
    obtain ⟨p,hp,he⟩ := ih _ h' hs
    refine ⟨_,add_mem ht hp,?_⟩
    rw [map_add, P.correction, he, sub_add_cancel]

include P

/-- Every small cycle filling in the union has a filling split over its two
members. The proof uses finite subdivision and no global mesh bound. -/
theorem small_fill (hv : IsOpen V) (hw : IsOpen W)
    (acyc : D.AcyclicAt n (V ∪ W)) (x : D.C (n+1))
    (hx : x ∈ D.small (n+1) V W) (hz : D.d n x = 0) :
    ∃ q ∈ D.onSet (n+2) V, ∃ r ∈ D.onSet (n+2) W, D.d (n+1) q + D.d (n+1) r = x := by
  have h : x ∈ D.onSet (n+1) (V ∪ W) :=
    sup_le (D.mono _ subset_union_left) (D.mono _ subset_union_right) hx
  obtain ⟨y,hy,he⟩ := acyc _ h hz
  obtain ⟨k,hk⟩ := P.shrink _ _ _ hv hw y hy
  obtain ⟨p,hp,hp'⟩ := P.small_fill_aux k y (by rwa [he]) hk
  obtain ⟨q,hq,r,hr,rfl⟩ := AddSubgroup.mem_sup.mp hp
  rw [map_add] at hp'
  exact ⟨q,hq,r,hr,hp'.trans he⟩

/-- If a cycle bounds in both members of an open cover with acyclic union
in the next degree, then it bounds in the intersection. -/
theorem intersection_fill (hv : IsOpen V) (hw : IsOpen W)
    (acyc : D.AcyclicAt (n+1) (V ∪ W)) {y p : D.C (n+2)}
    (hy : y ∈ D.onSet (n+2) V) (hp : p ∈ D.onSet (n+2) W)
    (he : D.d (n+1) p = D.d (n+1) y) :
    ∃ t ∈ D.onSet (n+2) (V ∩ W), D.d (n+1) t = D.d (n+1) y := by
  have hs : y - p ∈ D.small (n+2) V W :=
    sub_mem (AddSubgroup.mem_sup_left hy) (AddSubgroup.mem_sup_right hp)
  obtain ⟨q,hq,r,hr,h⟩ := P.small_fill hv hw acyc (y-p) hs (by rw [map_sub,he,sub_self])
  have heq : y - D.d (n+2) q = p + D.d (n+2) r := by
    rw [show y = (D.d (n+2) q + D.d (n+2) r) + p by rw [h,sub_add_cancel]]
    abel
  refine ⟨y - D.d (n+2) q,?_,by rw [map_sub,D.sq,sub_zero]⟩
  rw [D.inter,AddSubgroup.mem_inf]
  exact ⟨sub_mem hy (D.boundary _ _ _ hq), heq ▸ add_mem hp (D.boundary _ _ _ hr)⟩

end Subdivision
end Supported

namespace Line

variable {Z : Type*} [TopologicalSpace Z] [T2Space Z] {η : ℝ} (L : Line Z η)

/-- Relative cut lemma, reduced to the acyclicity of the unpunctured half-spaces
and the calculation for a single proper line in V. The side S can be taken to
be the side boundary of U above b + 2η and T that above b. -/
theorem relative_cut (b : ℝ) {D : Supported (ℝ × Z)} (P : D.Subdivision)
    (n : ℕ) {S T : Set (ℝ × Z)} (hs : S ⊆ upper (b+2*η)) (hst : S ⊆ T)
    (ha : D.AcyclicAt n (upper (b+2*η))) (hb : D.AcyclicAt (n+1) (upper b))
    (single : D.Kills n (L.V b) S (L.V b) S) :
    D.Kills n (L.complement (b+2*η)) S (L.complement b) T := by
  intro x hx hdx
  obtain ⟨hv,hw,hu,hi,hsub⟩ := L.open_cover b
  have hdeep : L.complement (b+2*η) ⊆ L.complement b := by
    intro y hy
    exact ⟨(hsub hy.1).1,hy.2⟩
  have hV : L.complement (b+2*η) ⊆ L.V b := hdeep.trans (hi ▸ inter_subset_left)
  obtain ⟨y,hy,hres⟩ := single x (D.mono _ hV hx) hdx
  have hxy : D.d (n+1) y ∈ D.onSet (n+1) (upper (b+2*η)) := by
    have h := sub_mem (D.mono _ (show L.complement (b+2*η) ⊆ upper (b+2*η) from
      sdiff_subset) hx) (D.mono _ hs hres)
    rwa [sub_sub_cancel] at h
  obtain ⟨p,hp,hp'⟩ := ha _ hxy (D.sq n y)
  obtain ⟨t,ht,ht'⟩ :=
    P.intersection_fill hv hw (hu ▸ hb) hy (D.mono _ hsub hp) hp'
  rw [hi] at ht
  exact ⟨t,ht,by rw [ht']; exact D.mono _ hst hres⟩

end Line
end
end WildKnot.Cut
