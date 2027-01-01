import Quadrisecants.LiftedSplitBar
import Quadrisecants.LiftedSplitExact

/-!
# The degree-two obstruction

Use the mapping cone of the difference of the two bar chain maps.
An overlap cycle killed on both sides can be capped with two chains,
producing a cone two-cycle. A filling forces the overlap component
itself to bound, by projection onto the last summand.
-/

namespace Quadrisecants.LiftedSplit
open Projective CutLabels Bar
noncomputable section

universe u
variable {G J S Γ : Type u} [Group G] [Group J] [Group S] [Group Γ]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}

local notation "R" => MonoidAlgebra ℚ Γ

def cone₂ (φ : G →* Γ) (ψ : J →* Γ) (i : S →* G) (j : S →* J) :
    ((G × G →₀ R) × (J × J →₀ R) × (S →₀ R)) →ₗ[R]
      (G →₀ R) × (J →₀ R) × R where
  toFun x := (d₂ (rho φ) x.1 + edge i x.2.2, d₂ (rho ψ) x.2.1 - edge j x.2.2,
    -d₁ (rho (φ.comp i)) x.2.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, neg_add]
    exact Prod.ext (add_add_add_comm _ _ _ _) (Prod.ext (add_sub_add_comm _ _ _ _) rfl)
  map_smul' a x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul,
      Prod.smul_mk, smul_add, smul_sub, smul_neg]

def cone₃ (φ : G →* Γ) (ψ : J →* Γ) (i : S →* G) (j : S →* J) :
    ((G × G × G →₀ R) × (J × J × J →₀ R) × (S × S →₀ R)) →ₗ[R]
      (G × G →₀ R) × (J × J →₀ R) × (S →₀ R) where
  toFun x := (d₃ (rho φ) x.1 + triangle i x.2.2, d₃ (rho ψ) x.2.1 - triangle j x.2.2,
    -d₂ (rho (φ.comp i)) x.2.2)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, neg_add]
    exact Prod.ext (add_add_add_comm _ _ _ _) (Prod.ext (add_sub_add_comm _ _ _ _) rfl)
  map_smul' a x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, map_smul,
      Prod.smul_mk, smul_add, smul_sub, smul_neg]

variable (sq : φ.comp i = ψ.comp j)

include sq in
theorem cone₂_cone₃ (x) : cone₂ φ ψ i j (cone₃ φ ψ i j x) = 0 := by
  have e : (rho ψ).comp j = rho (φ.comp i) := by rw [sq]; rfl
  have f : (rho φ).comp i = rho (φ.comp i) := rfl
  change (d₂ (rho φ) (d₃ (rho φ) x.1 + triangle i x.2.2) +
      edge i (-d₂ (rho (φ.comp i)) x.2.2),
    d₂ (rho ψ) (d₃ (rho ψ) x.2.1 - triangle j x.2.2) -
      edge j (-d₂ (rho (φ.comp i)) x.2.2),
    -d₁ (rho (φ.comp i)) (-d₂ (rho (φ.comp i)) x.2.2)) = 0
  simp only [map_add, map_sub, map_neg, d₂_d₃, d₁_d₂, d₂_triangle, e, f, zero_add,
    add_neg_cancel, zero_sub, sub_self, neg_zero]
  rfl

/-- Vanishing of degree-two homology of the double mapping cylinder
in the bar model. -/
def H₂Zero (φ : G →* Γ) (ψ : J →* Γ) (i : S →* G) (j : S →* J) : Prop :=
  (cone₂ φ ψ i j).ker ≤ (cone₃ φ ψ i j).range

theorem signed_mkQ (x : S →₀ R) :
    signed sq ((relations (rho (φ.comp i))).mkQ x) =
      ((relations (rho φ)).mkQ (edge i x), -(relations (rho ψ)).mkQ (edge j x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp; rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy, Prod.mk_add_mk, neg_add]
  | single s a =>
    rw [show Finsupp.single s a = a • (Finsupp.single s 1 : S →₀ R) from by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
    change a • signed sq (d (rho (φ.comp i)) s) = _
    rw [signed_d, map_smul, map_smul, map_smul, map_smul, Prod.smul_mk, smul_neg]
    simp only [edge, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, d]

theorem cycleInjective_of_h₂zero (h : H₂Zero φ ψ i j) : CycleInjective sq := by
  intro w hw h0
  obtain ⟨x,rfl⟩ := (relations (rho (φ.comp i))).mkQ_surjective w
  rw [signed_mkQ] at h0
  have left : (relations (rho φ)).mkQ (edge i x) = 0 := congrArg Prod.fst h0
  have right : -(relations (rho ψ)).mkQ (edge j x) = 0 := congrArg Prod.snd h0
  obtain ⟨a,ha⟩ := (zero_iff _ _).mp left
  obtain ⟨b,hb⟩ := (zero_iff _ _).mp (neg_eq_zero.mp right)
  have z : (-a,b,x) ∈ (cone₂ φ ψ i j).ker := by
    apply LinearMap.mem_ker.mpr
    change (d₂ (rho φ) (-a) + edge i x, d₂ (rho ψ) b - edge j x, -d₁ (rho (φ.comp i)) x) = 0
    change d₁ (rho (φ.comp i)) x = 0 at hw
    rw [map_neg, ha, hb, neg_add_cancel, sub_self, hw, neg_zero]
    rfl
  obtain ⟨c,hc⟩ := h z
  have t : -d₂ (rho (φ.comp i)) c.2.2 = x := congrArg (fun y => y.2.2) hc
  exact (zero_iff _ _).mpr ⟨-c.2.2, (map_neg _ _).trans t⟩

open CategoryTheory GrpCat in
theorem of_cone {T : Type*}
    (p : IsPushout (ofHom i) (ofHom j) (ofHom φ) (ofHom ψ))
    (B : S ≃* FreeGroup T) (h : H₂Zero φ ψ i j) :
    Nonempty (LiftedPaths.KernelPeriods φ) :=
  of_pushout p B (cycleInjective_of_h₂zero _ h)

end
end Quadrisecants.LiftedSplit
