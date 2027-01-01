import Quadrisecants.EndCollarRetained
import Quadrisecants.EndCollarCannon

/-!
# Restricting the boundary collar to a disk or annulus

The removed patch is open in the boundary, its closure misses the
missing set, and it contains every point of the compact obstruction
on the boundary. These conditions suffice to restrict a full collar.
-/

namespace Quadrisecants.EndCollar
open Set Topology unitInterval
noncomputable section

universe u
variable {Y : Type*} {N S : Type u} [TopologicalSpace Y] [TopologicalSpace N]
    [TopologicalSpace S] {Λ : Set N} {D : Set S} {c : C(S × I,N)}

def restrict (c : C(S × I,N)) (D : Set S) : C(↥Dᶜ × I,N) :=
  ⟨fun q => c (q.1.val,q.2),c.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩

theorem restrict_injective (inj : Function.Injective c) (D : Set S) :
    Function.Injective (restrict c D) := by
  intro x y eq
  have h : (x.1.val,x.2) = (y.1.val,y.2) := inj eq
  exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2

variable [CompactSpace S] [T2Space N]

theorem restrict_near (near : Λ ⊆ interior (range c))
    (free : ∀ q : S × I, 0 < q.2 → c q ∉ Λ)
    (away : ∀ z ∈ closure D, c (z,0) ∉ Λ) :
    Λ ⊆ interior (range (restrict c D)) := by
  let A := c '' (closure D ×ˢ univ)
  have closed : IsClosed A :=
    ((isClosed_closure.isCompact.prod isCompact_univ).image c.continuous).isClosed
  have off : Λ ⊆ Aᶜ := by
    rintro _ hx ⟨⟨z,t⟩,⟨hz,_⟩,rfl⟩
    rcases eq_or_lt_of_le (show 0 ≤ t from nonneg') with e | lt
    · subst t
      exact away z hz hx
    exact free (z,t) lt hx
  have sub : interior (range c) \ A ⊆ range (restrict c D) := by
    rintro x ⟨hx,ha⟩
    obtain ⟨q,rfl⟩ := interior_subset hx
    have hq : q.1 ∉ D := fun h => ha ⟨q,⟨subset_closure h,mem_univ _⟩,rfl⟩
    exact ⟨(⟨q.1,hq⟩,q.2),rfl⟩
  exact fun _ hx => interior_maximal sub (isOpen_interior.sdiff closed) ⟨near hx,off hx⟩

variable [CompactSpace N] {K L J O U : Set Y} {p : Y}

theorem Retained.hasEnd (R : Retained K L J O p U) (e : ↥Λᶜ ≃ₜ ↥(L \ J))
    (inj : Function.Injective c) (near : Λ ⊆ interior (range c))
    (free : ∀ q : S × I, 0 < q.2 → c q ∉ Λ)
    (op : IsOpen D) (away : ∀ z ∈ closure D, c (z,0) ∉ Λ)
    (bad : ∀ z : S, ∀ y : ↥Λᶜ, c (z,0) = y.val → (e y).val ∉ O → z ∈ D)
    (shape : AbelianLoops ↥Dᶜ) : HasEnd.{u} K p (U \ K) := by
  let _ := isCompact_iff_compactSpace.mp op.isClosed_compl.isCompact
  refine ⟨N,↥Dᶜ,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,shape,
    ⟨R.chart e (restrict c D) (restrict_injective inj D)
      (restrict_near near free away) (fun q h => free (q.1.val,q.2) h) ?_⟩⟩
  intro z y eq
  exact by_contra fun h => z.property (bad z y eq h)

end
end Quadrisecants.EndCollar
