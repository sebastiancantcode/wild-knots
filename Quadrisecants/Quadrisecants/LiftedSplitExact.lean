import Quadrisecants.LiftedSplit

/-!
# Exactness of the signed map from the group pushout

The cokernel of the overlap map receives compatible derivations from
the two groups. Glue their graphs to a derivation of the ambient group.
Evaluating this derivation linearly on endpoints shows that the sum
of the two boundary maps detects every class of the cokernel.
-/

namespace Quadrisecants.LiftedSplit
open Projective CutLabels CategoryTheory GrpCat
noncomputable section

universe u
variable {G J S Γ : Type u} [Group G] [Group J] [Group S] [Group Γ]
  {φ : G →* Γ} {ψ : J →* Γ} {i : S →* G} {j : S →* J}
  (p : IsPushout (ofHom i) (ofHom j) (ofHom φ) (ofHom ψ))

local notation "R" => MonoidAlgebra ℚ Γ
local notation "L" => (MonoidAlgebra.of ℚ Γ)

section Glue
variable {M : Type u} [AddCommGroup M] [Module (MonoidAlgebra ℚ Γ) M]

def graphOver {z : G → M} (h : Crossed (rho φ) z) : G →* Extension L M where
  toFun g := ⟨φ g, z g⟩
  map_one' := by
    have e := h 1 1
    rw [one_mul, map_one, one_smul] at e
    exact Extension.ext (map_one φ) (add_left_cancel (e.symm.trans (add_zero _).symm))
  map_mul' g h' := Extension.ext (map_mul φ g h') (h g h')

def fstHom (Γ M : Type u) [Group Γ] [AddCommGroup M] [Module (MonoidAlgebra ℚ Γ) M] :
    Extension (MonoidAlgebra.of ℚ Γ) M →* Γ where
  toFun := Extension.group
  map_one' := rfl
  map_mul' _ _ := rfl

include p in
theorem glue_crossed {z : G → M} {t : J → M} (hz : Crossed (rho φ) z)
    (ht : Crossed (rho ψ) t) (eq : ∀ s, z (i s) = t (j s)) :
    ∃ w : Γ → M, Crossed L w ∧ (∀ g, w (φ g) = z g) ∧ ∀ h, w (ψ h) = t h := by
  have e : (graphOver hz).comp i = (graphOver ht).comp j :=
    MonoidHom.ext fun s => Extension.ext (DFunLike.congr_fun (agree_of_isPushout p) s) (eq s)
  obtain ⟨w, hg, hj⟩ := glue_homs_of_isPushout p _ _ e
  have proj : ofHom ((fstHom Γ M).comp w) = ofHom (MonoidHom.id Γ) := by
    apply p.hom_ext
    · apply GrpCat.hom_ext
      exact MonoidHom.ext fun g => congrArg Extension.group (DFunLike.congr_fun hg g)
    · apply GrpCat.hom_ext
      exact MonoidHom.ext fun h => congrArg Extension.group (DFunLike.congr_fun hj h)
  have id (a) : (w a).group = a := DFunLike.congr_fun (congrArg GrpCat.Hom.hom proj) a
  refine ⟨fun a => (w a).shift, ?_, fun g => congrArg Extension.shift (DFunLike.congr_fun hg g),
    fun h => congrArg Extension.shift (DFunLike.congr_fun hj h)⟩
  intro a b
  dsimp only
  rw [map_mul]
  change (w a).shift + L (w a).group • (w b).shift = _
  rw [id]

variable [Module ℚ M] [IsScalarTower ℚ (MonoidAlgebra ℚ Γ) M]

def potential (w : Γ → M) : R →+ M :=
  (Finsupp.linearCombination ℚ w).toAddMonoidHom.comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [Group Γ] [Module (MonoidAlgebra ℚ Γ) M] [IsScalarTower ℚ (MonoidAlgebra ℚ Γ) M] in
theorem potential_single (w : Γ → M) (x : Γ) (c : ℚ) :
    potential w (MonoidAlgebra.single x c) = c • w x :=
  Finsupp.linearCombination_single ℚ (v := w) c x

theorem potential_diff {w : Γ → M} (hw : Crossed L w) (a : R) (h : Γ) :
    potential w (a * (L h - 1)) = a • w h := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => rw [zero_mul, map_zero, zero_smul]
  | add a b ha hb => rw [add_mul, map_add, ha, hb, add_smul]
  | single x c =>
    rw [mul_sub, mul_one, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single,
      mul_one, map_sub, potential_single, potential_single, hw, smul_add, add_sub_cancel_left,
      ← smul_assoc, MonoidAlgebra.of_apply, MonoidAlgebra.smul_single', mul_one]

theorem potential_boundary {w : Γ → M} (hw : Crossed L w)
    (A : PG (rho φ) →ₗ[R] M) (e : ∀ g, w (φ g) = A (d (rho φ) g)) (v : PG (rho φ)) :
    potential w (boundary (rho φ) v) = A v := by
  obtain ⟨x, rfl⟩ := (relations (rho φ)).mkQ_surjective v
  induction x using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, map_add]
  | single g a =>
    have t : Finsupp.single g a = a • (Finsupp.single g 1 : G →₀ R) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [t, map_smul]
    change potential w (boundary (rho φ) (a • d (rho φ) g)) = A (a • d (rho φ) g)
    rw [map_smul, boundary_d, smul_eq_mul, map_smul A]
    exact (potential_diff hw a (φ g)).trans (congrArg (a • ·) (e g))

end Glue

theorem boundary_outside (sq : φ.comp i = ψ.comp j) (w : PG (rho (φ.comp i))) :
    boundary (rho ψ) (signed sq w).2 = -boundary (rho (φ.comp i)) w := by
  have e : (boundary (rho ψ)).comp ((LinearMap.snd R _ _).comp (signed sq)) =
      -boundary (rho (φ.comp i)) := by
    apply Projective.hom_ext
    intro s
    rw [LinearMap.comp_apply, LinearMap.comp_apply, signed_d, LinearMap.snd_apply,
      map_neg, boundary_d, LinearMap.neg_apply, boundary_d, sq]
    rfl
  exact LinearMap.congr_fun e w

/-- Exactness at the two relative modules, without freeness or an
assumption on the second homology of the ambient cover. -/
theorem exact_iff (x : PG (rho φ)) (y : PG (rho ψ)) :
    (∃ w, signed (agree_of_isPushout p) w = (x, y)) ↔
      boundary (rho φ) x + boundary (rho ψ) y = 0 := by
  let sq := agree_of_isPushout p
  constructor
  · rintro ⟨w, e⟩
    have h : boundary (rho φ) (signed sq w).1 + boundary (rho ψ) (signed sq w).2 = 0 := by
      rw [boundary_signed, boundary_outside, add_neg_cancel]
    rwa [show signed sq w = (x, y) from e] at h
  · intro h
    let Q := (signed sq).range.mkQ
    let I := Q.comp (LinearMap.inl R _ _)
    let O := Q.comp (LinearMap.inr R _ _)
    have eq (s : S) : I (d (rho φ) (i s)) = O (d (rho ψ) (j s)) := by
      change Q (d (rho φ) (i s), 0) = Q (0, d (rho ψ) (j s))
      rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨d (rho (φ.comp i)) s, ?_⟩
      rw [signed_d, Prod.mk_sub_mk, sub_zero, zero_sub]
    obtain ⟨w, hw, hi, ho⟩ := glue_crossed p ((crossed_d _).map I) ((crossed_d _).map O) eq
    have e : I x + O y = 0 := by
      rw [← potential_boundary hw I hi x, ← potential_boundary hw O ho y, ← map_add, h, map_zero]
    change Q (x, 0) + Q (0, y) = 0 at e
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at e
    exact e

/-- Absolute cycles in the module represented by the crossed presentation. -/
abbrev Cycles (φ : G →* Γ) := (boundary (rho φ)).ker

def cyclesMap (sq : φ.comp i = ψ.comp j) :
    Cycles (φ.comp i) →ₗ[R] Cycles φ × Cycles ψ where
  toFun w :=
    (⟨(signed sq w.val).1, LinearMap.mem_ker.mpr
      ((boundary_signed sq _).trans (LinearMap.mem_ker.mp w.property))⟩,
     ⟨(signed sq w.val).2, LinearMap.mem_ker.mpr
      ((boundary_outside sq _).trans (by rw [LinearMap.mem_ker.mp w.property, neg_zero]))⟩)
  map_add' x y := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (map_add (signed sq) x.val y.val)
    · exact congrArg Prod.snd (map_add (signed sq) x.val y.val)
  map_smul' a x := by
    apply Prod.ext <;> apply Subtype.ext
    · exact congrArg Prod.fst (map_smul (signed sq) a x.val)
    · exact congrArg Prod.snd (map_smul (signed sq) a x.val)

theorem cycles_surjective : Function.Surjective (cyclesMap (agree_of_isPushout p)) := by
  rintro ⟨x,y⟩
  obtain ⟨w, hw⟩ := (exact_iff p x.val y.val).mpr (by
    rw [LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property, add_zero])
  have hz : w ∈ Cycles (φ.comp i) := by
    apply LinearMap.mem_ker.mpr
    rw [← boundary_signed (agree_of_isPushout p), hw]
    exact LinearMap.mem_ker.mp x.property
  exact ⟨⟨w,hz⟩, Prod.ext (Subtype.ext (congrArg Prod.fst hw))
    (Subtype.ext (congrArg Prod.snd hw))⟩

/-- The equivariant Mayer–Vietoris splitting. Linearity is over the
full group ring, so the inverse commutes with every deck change. -/
def splitting (inj : CycleInjective (agree_of_isPushout p)) :
    Cycles (φ.comp i) ≃ₗ[R] Cycles φ × Cycles ψ :=
  LinearEquiv.ofBijective (cyclesMap (agree_of_isPushout p)) ⟨by
    intro x y h
    apply Subtype.ext
    apply injective _ inj
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst h))
      (congrArg Subtype.val (congrArg Prod.snd h)), cycles_surjective p⟩

/-- Lift every inside cycle by applying the overlap period to the
inverse image of (x,0). The lift is linear over the deck group ring. -/
theorem lift_cycles {T : Type*} (B : S ≃* FreeGroup T)
    (inj : CycleInjective (agree_of_isPushout p)) :
    ∃ β : Cycles φ →ₗ[R] (G →₀ R), ∀ x, (relations (rho φ)).mkQ (β x) = x.val := by
  obtain ⟨α, hα⟩ := overlap (agree_of_isPushout p) B
  let e := splitting p inj
  let b := e.symm.toLinearMap.comp (LinearMap.inl R _ _)
  refine ⟨(α.comp (Cycles (φ.comp i)).subtype).comp b, fun x => ?_⟩
  change (relations (rho φ)).mkQ (α (b x).val) = x.val
  rw [hα]
  exact congrArg (fun t : Cycles φ × Cycles ψ => t.1.val) (e.apply_symm_apply (x, 0))

end
end Quadrisecants.LiftedSplit
