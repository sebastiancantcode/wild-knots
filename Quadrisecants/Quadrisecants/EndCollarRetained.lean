import Quadrisecants.EndCollar

/-!
# Retaining one subarc in the spatial compactum

The small-parameter argument uses just a compact spatial set L, a
retained subset J of the arc K, and a relatively open neighborhood O
in L meeting K exactly in J. The missing-boundary homeomorphism sends
the surviving part of the new compactification to L minus J.
-/

namespace Quadrisecants.EndCollar
open Set Topology unitInterval
noncomputable section

variable {Y N P : Type*} [TopologicalSpace Y] [TopologicalSpace N] [TopologicalSpace P]
    {K L J O U : Set Y} {p : Y} {Λ : Set N}

/-- A relative neighborhood in the cut space. -/
structure Retained (K L J O : Set Y) (p : Y) (U : Set Y) : Prop where
  compact : IsCompact L
  near : p ∈ interior L
  retained : p ∈ J
  openRel : IsOpen ((Subtype.val : L → Y) ⁻¹' O)
  meets : O ∩ K = J
  inTarget : O ⊆ U

namespace Retained

variable (R : Retained K L J O p U) (e : ↥Λᶜ ≃ₜ ↥(L \ J))
include R

theorem obstruction : IsCompact (L \ O) := by
  let _ := isCompact_iff_compactSpace.mp R.compact
  have h := R.openRel.isClosed_compl.isCompact.image continuous_subtype_val
  have eq : (Subtype.val : L → Y) '' ((Subtype.val : L → Y) ⁻¹' O)ᶜ = L \ O := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.property,hy⟩
    · exact fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩
  rwa [eq] at h

theorem compact_preimage :
    IsCompact {y : ↥Λᶜ | (e y).val ∉ O} := by
  let f (y : ↥Λᶜ) := (e y).val
  have emb : IsEmbedding f := IsEmbedding.subtypeVal.comp e.isEmbedding
  rw [emb.isCompact_iff]
  have eq : f '' {y : ↥Λᶜ | (e y).val ∉ O} = L \ O := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨(e y).property.1,hy⟩
    · intro hx
      have off : x ∉ J := by
        rw [← R.meets]
        exact fun h => hx.2 h.1
      obtain ⟨y,hy⟩ := e.surjective ⟨x,hx.1,off⟩
      refine ⟨y,?_,?_⟩
      · change (e y).val ∉ O
        rw [hy]
        exact hx.2
      · exact congrArg Subtype.val hy
  rw [eq]
  exact R.obstruction

/-- The compact obstruction is obtained directly from the relative
neighborhood. Only the surviving points of the bottom have to land
in that neighborhood. -/
def chart (R : Retained K L J O p U) (e : ↥Λᶜ ≃ₜ ↥(L \ J))
    (c : C(P × I,N)) (inj : Function.Injective c) (near : Λ ⊆ interior (range c))
    (free : ∀ q : P × I, 0 < q.2 → c q ∉ Λ)
    (bottom : ∀ z : P, ∀ y : ↥Λᶜ, c (z,0) = y.val → (e y).val ∈ O) :
    Chart N P K p (U \ K) where
  Λ := Λ
  place y := (e y).val
  embedded := IsEmbedding.subtypeVal.comp e.isEmbedding
  absent := by
    rintro ⟨y,hy⟩
    change (e y).val = p at hy
    exact (e y).property.2 (hy.symm ▸ R.retained)
  covers := by
    refine ⟨interior L,isOpen_interior,R.near,fun x hx => ?_⟩
    have off : x ∉ J := by
      rw [← R.meets]
      exact fun h => hx.2 h.2
    obtain ⟨y,hy⟩ := e.surjective ⟨x,interior_subset hx.1,off⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  D := Subtype.val '' {y : ↥Λᶜ | (e y).val ∉ O}
  compact := (R.compact_preimage e).image continuous_subtype_val
  outside := by
    intro y hy
    have h : (e y).val ∈ O := by_contra fun h => hy ⟨y,h,rfl⟩
    exact ⟨R.inTarget h,fun hk => (e y).property.2 (R.meets.subset ⟨h,hk⟩)⟩
  c := c
  inj := inj
  near := near
  free := free
  bottom := by
    rintro z ⟨y,hy,eq⟩
    exact hy (bottom z y eq.symm)

end Retained
end
end Quadrisecants.EndCollar
