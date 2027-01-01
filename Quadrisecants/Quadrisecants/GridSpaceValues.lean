import Quadrisecants.GridSpaceFace
import Quadrisecants.GridSpaceRepresent
import Quadrisecants.GridSpaceRefine
import Quadrisecants.GridSupportBoundary

/-! The value of a finite cubic filling along the deleted set is
independent of the chosen incident cube. At an individual point of the
set this even gives a constant value on an ambient neighborhood. -/
namespace Quadrisecants.LiftedSplit.Grid
open Set Filter Topology
noncomputable section

variable {K L : Set Space} {n : ℕ} {M : Type*} [AddCommGroup M]
  {v : Cube →₀ M} {f : K → M}

theorem Represents.support (h : Represents n v f) :
    SupportedIn (faceCell n) Kᶜ (boundaryOver ℤ v) := by
  intro g hn x hx hk
  exact hn (sub_eq_zero.mpr ((h ⟨x,hk⟩ g.2 hx.1).trans (h ⟨x,hk⟩ (below g) hx.2).symm))

theorem Represents.restrict (h : Represents n v f) (sub : L ⊆ K) :
    Represents n v (fun x : L => f ⟨x,sub x.property⟩) :=
  fun x => h ⟨x,sub x.property⟩

theorem Represents.eq_zero_iff (h : Represents n v f) :
    (∀ x, f x = 0) ↔ SupportedIn (cell n) Kᶜ v := by
  constructor
  · intro z p hp x hx hk
    exact hp ((h ⟨x,hk⟩ p hx).trans (z _))
  · intro s x
    rw [← h x _ (mem_locate n x)]
    exact by_contra fun ne => s _ ne (mem_locate n x) x.property

theorem supported_faces_iff :
    SupportedIn (faceCell n) Kᶜ (boundaryOver ℤ v) ↔
      ∀ g : Face, (K ∩ faceCell n g).Nonempty → v g.2 = v (below g) := by
  constructor
  · rintro h g ⟨x,hk,hx⟩
    exact sub_eq_zero.mp (by_contra fun hn => h g hn hx hk)
  · intro h g hn x hx hk
    exact hn (sub_eq_zero.mpr (h g ⟨x,hk,hx⟩))

namespace SupportedIn

variable (h : SupportedIn (faceCell n) Kᶜ (boundaryOver ℤ v))
include h

theorem represents :
    Represents n v (fun x : K => v (locate n x)) :=
  fun x _ hx => incident_eq
    (fun g hg => supported_faces_iff.mp h g ⟨x,x.property,hg⟩) hx (mem_locate n x)

theorem locally_constant :
    IsLocallyConstant (fun x : K => v (locate n x)) :=
  locally_constant_cubes (supported_faces_iff.mp h)

theorem eventually_constant (x : Space) (hx : x ∈ K) :
    ∀ᶠ y in 𝓝 x, v (locate n y) = v (locate n x) :=
  eventually_eq_cube (fun g hg => supported_faces_iff.mp h g ⟨x,hx,hg⟩) (mem_locate n x)

theorem zero_iff :
    SupportedIn (cell n) Kᶜ v ↔ ∀ x ∈ K, v (locate n x) = 0 := by
  rw [← h.represents.eq_zero_iff]
  exact ⟨fun e x hx => e ⟨x,hx⟩,fun e x => e x x.property⟩

end SupportedIn

theorem Represents.refine {v : Cube →₀ ℤ} {f : K → ℤ} (h : Represents n v f) :
    Represents (n+1) (refineCube v) f :=
  fun x p hx => h x _ (cell_parent n p hx)

theorem SupportedIn.refine_value {v : Cube →₀ ℤ}
    (h : SupportedIn (faceCell n) Kᶜ (boundaryOver ℤ v)) (x : Space) (hx : x ∈ K) :
    refineCube v (locate (n+1) x) = v (locate n x) :=
  h.represents.refine ⟨x,hx⟩ _ (mem_locate (n+1) x)

theorem cube_values_onto (hk : IsCompact K) (hf : IsLocallyConstant f) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ v : Cube →₀ M,
      SupportedIn (faceCell n) Kᶜ (boundaryOver ℤ v) ∧
      ∀ x : K, v (locate n x) = f x := by
  obtain ⟨N,hN⟩ := represent_cubes hk hf
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨v,hv,_⟩ := hN n hn
  exact ⟨v,hv.support,fun x => hv x _ (mem_locate n x)⟩

end
end Quadrisecants.LiftedSplit.Grid
