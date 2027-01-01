import Quadrisecants.Strebel

/-!
# Detecting twisted degree-two exactness by ordinary homology

For a two-dimensional chain model apply the support theorem directly.
With three-cells, adjoin the projection onto their pivot faces to the
boundary equations. This works for arbitrary numbers of edges and faces.
-/

namespace Quadrisecants.LiftedSplit.Chains
open SupportDrop Rank LocalImage
noncomputable section

variable {A B C R k : Type*} [Ring R] [Field k] (ε : R →+* k)

/-- Apply the coefficient homomorphism to each column of a free map. -/
def reduce (d : (A →₀ R) →ₗ[R] B →₀ R) : (A →₀ k) →ₗ[k] B →₀ k :=
  Finsupp.linearCombination k fun i => (d (Finsupp.single i 1)).mapRange ε (map_zero ε)

def component (d : (A →₀ R) →ₗ[R] B →₀ R) (b : B) : (A →₀ R) →ₗ[R] R :=
  (Finsupp.lapply b).comp d

theorem reduce_apply (d : (A →₀ R) →ₗ[R] B →₀ R) (x : A →₀ k) (b : B) :
    reduce ε d x b = extendForm ε (component d b) x := by
  have e : extendForm ε (component d b) = component (reduce ε d) b := by
    apply extendForm_eq_of_basis
    intro i
    simp only [component, LinearMap.comp_apply, Finsupp.lapply_apply, reduce,
      Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply]
  rw [e]
  rfl

theorem reduce_mapRange (d : (A →₀ R) →ₗ[R] B →₀ R) (x : A →₀ R) :
    reduce ε d (x.mapRange ε (map_zero ε)) = (d x).mapRange ε (map_zero ε) := by
  ext b
  rw [reduce_apply, extendForm_mapRange]
  rfl

theorem reduce_comp (d : (A →₀ R) →ₗ[R] B →₀ R) (e : (B →₀ R) →ₗ[R] C →₀ R) :
    reduce ε (e.comp d) = (reduce ε e).comp (reduce ε d) := by
  apply Finsupp.lhom_ext
  intro a x
  rw [show Finsupp.single a x = x • (Finsupp.single a 1 : A →₀ k) from by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one], map_smul, map_smul,
    LinearMap.comp_apply]
  unfold reduce
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single,
    one_smul, one_smul, LinearMap.comp_apply]
  exact congrArg (x • ·) (reduce_mapRange ε e (d (Finsupp.single a 1))).symm

theorem reduce_surjective (d : (A →₀ R) →ₗ[R] B →₀ R) (h : Function.Surjective d) :
    Function.Surjective (reduce ε d) := by
  intro v
  induction v using Finsupp.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b, map_add _ _ _⟩
  | single b x =>
    obtain ⟨a,ha⟩ := h (Finsupp.single b 1)
    refine ⟨x • (a.mapRange ε (map_zero ε)), ?_⟩
    rw [map_smul, reduce_mapRange, ha, Finsupp.mapRange_single, map_one,
      Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Number the cells in reverse collapse order. The boundary of a cell
contains its own pivot with a unit coefficient, and may meet lower pivots. -/
theorem unit_triangular (D : (C →₀ R) →ₗ[R] C →₀ R) (r : C → ℕ)
    (diag : ∀ i, IsUnit (D (Finsupp.single i 1) i))
    (tri : ∀ i j, j ≠ i → D (Finsupp.single i 1) j ≠ 0 → r j < r i) :
    Function.Surjective D := by
  have single (n : ℕ) : ∀ i, r i < n → ∀ a, Finsupp.single i a ∈ D.range := by
    induction n with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ n ih =>
      intro i hi a
      let y := D (Finsupp.single i 1)
      let w := y - Finsupp.single i (y i)
      have hw : w ∈ D.range := by
        rw [← Finsupp.sum_single w, Finsupp.sum]
        apply Submodule.sum_mem
        intro j hj
        have ne := Finsupp.mem_support_iff.mp hj
        have hji : j ≠ i := by
          rintro rfl
          exact ne (by simp [w])
        have hy : y j ≠ 0 := by
          simpa only [w, Finsupp.sub_apply, Finsupp.single_eq_of_ne hji, sub_zero] using ne
        exact ih j (lt_of_lt_of_le (tri i j hji hy) (Nat.le_of_lt_succ hi)) _
      have hy : y ∈ D.range := ⟨_,rfl⟩
      have hm : Finsupp.single i (y i) ∈ D.range := by
        simpa only [w, sub_sub_cancel] using D.range.sub_mem hy hw
      obtain ⟨u, hu⟩ := diag i
      have hu' : y i = (u : R) := hu.symm
      have ha := D.range.smul_mem (a * ↑u⁻¹) hm
      rwa [Finsupp.smul_single, smul_eq_mul, hu', mul_assoc, Units.inv_mul, mul_one] at ha
  intro x
  change x ∈ D.range
  rw [← Finsupp.sum_single x, Finsupp.sum]
  exact Submodule.sum_mem _ (fun i _ => single (r i + 1) i (Nat.lt_succ_self _) _)

section GroupRing
variable {Γ : Type*} [Group Γ] (hi : LocallyIndicable Γ)
local notation "Λ" => MonoidAlgebra ℚ Γ
local notation "ε₀" => AlgHom.toRingHom (augmentation (k := ℚ) (P := Γ))

abbrev ordinary (d : (A →₀ Λ) →ₗ[Λ] B →₀ Λ) := reduce ε₀ d

include hi in
theorem joint (d : (A →₀ Λ) →ₗ[Λ] B →₀ Λ) (p : (A →₀ Λ) →ₗ[Λ] C →₀ Λ)
    (h : ∀ x, ordinary d x = 0 → ordinary p x = 0 → x = 0)
    (x) (hd : d x = 0) (hp : p x = 0) : x = 0 := by
  let U : B ⊕ C → (A →₀ Λ) →ₗ[Λ] Λ := Sum.elim (component d) (component p)
  apply zero_of_augmented_injective (detects hi) U _ x
  · rintro (b | c)
    · exact DFunLike.congr_fun hd b
    · exact DFunLike.congr_fun hp c
  · apply eq_bot_iff.mpr
    intro v hv
    have e := LinearMap.mem_ker.mp hv
    rw [Submodule.mem_bot]
    apply h
    · ext b
      rw [ordinary, reduce_apply]
      exact congrFun e (.inl b)
    · ext c
      rw [ordinary, reduce_apply]
      exact congrFun e (.inr c)

include hi in
theorem two_dimensional (d : (A →₀ Λ) →ₗ[Λ] B →₀ Λ)
    (h : Function.Injective (ordinary d)) : Function.Injective d := by
  intro x y e
  have h0 : d (x-y) = 0 := by rw [map_sub, e, sub_self]
  exact sub_eq_zero.mp (joint hi d d (fun _ he _ => h (he.trans (map_zero _).symm)) _ h0 h0)

include hi in
/-- It suffices that the projected three-cell boundary be onto. Its
ordinary reduction is then an automorphism in finite dimension. -/
theorem three_dimensional [Finite C]
    (d : (A →₀ Λ) →ₗ[Λ] B →₀ Λ) (e : (C →₀ Λ) →ₗ[Λ] A →₀ Λ)
    (p : (A →₀ Λ) →ₗ[Λ] C →₀ Λ) (sur : Function.Surjective (p.comp e))
    (complex : ∀ z, d (e z) = 0) (h : (ordinary d).ker ≤ (ordinary e).range) :
    d.ker ≤ e.range := by
  have onto := reduce_surjective ε₀ _ sur
  rw [reduce_comp] at onto
  have hinj := LinearMap.injective_iff_surjective.mpr onto
  have detect (x) (hd : ordinary d x = 0) (hp : ordinary p x = 0) : x = 0 := by
    obtain ⟨z,rfl⟩ := h (LinearMap.mem_ker.mpr hd)
    have hz : z = 0 := hinj (hp.trans (map_zero _).symm)
    rw [hz, map_zero]
  intro x hx
  obtain ⟨z,hz⟩ := sur (p x)
  rw [LinearMap.comp_apply] at hz
  refine ⟨z, sub_eq_zero.mp (joint hi d p detect (e z - x) ?_ ?_)⟩
  · rw [map_sub, complex, LinearMap.mem_ker.mp hx, sub_self]
  · rw [map_sub, hz, sub_self]

include hi in
theorem collapse [Finite C]
    (d : (A →₀ Λ) →ₗ[Λ] B →₀ Λ) (e : (C →₀ Λ) →ₗ[Λ] A →₀ Λ)
    (face : C ↪ A) (r : C → ℕ)
    (diag : ∀ i, IsUnit (e (Finsupp.single i 1) (face i)))
    (tri : ∀ i j, j ≠ i → e (Finsupp.single i 1) (face j) ≠ 0 → r j < r i)
    (complex : ∀ z, d (e z) = 0) (h : (ordinary d).ker ≤ (ordinary e).range) :
    d.ker ≤ e.range :=
  three_dimensional hi d e (Finsupp.lcomapDomain face face.injective)
    (unit_triangular _ r diag tri) complex h

end GroupRing
end
end Quadrisecants.LiftedSplit.Chains
