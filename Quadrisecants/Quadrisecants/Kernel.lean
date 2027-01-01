import Quadrisecants.Rank
import Quadrisecants.Support
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The common kernel in Section 4.2

Rows index the free basis, columns the equations. Coefficients multiply
the entries on the left, also over noncommutative division rings.
The external hypothesis concerns cokernels of *finite* matrices only.
Neither index set of the common kernel needs to be finite.
-/

namespace Quadrisecants.Rank

noncomputable section

open Module

universe u v

variable {R K D : Type*} [Ring R] [DivisionRing K] [DivisionRing D]
variable {I : Type u} {J : Type v}

/-- The family of linear equations represented by an arbitrary matrix.
Input vectors have finite support. The outputs need not. -/
def equations (e : R →+* D) (T : I → J → R) :
    (I →₀ D) →ₗ[D] (J → D) :=
  LinearMap.pi fun j => Finsupp.linearCombination D fun i => e (T i j)

theorem equations_apply (e : R →+* D) (T : I → J → R) (x : I →₀ D) (j : J) :
    equations e T x j = x.sum (fun i a => a * e (T i j)) := by
  rw [equations, LinearMap.pi_apply, Finsupp.linearCombination_apply]
  rfl

/-- The input from Sánchez-Peralta's universality theorem specialized
to cokernels of finite presentations, with the second division-ring
map given by augmentation. In the application K = ℚ and R = ℚ[Π]. -/
def CokernelComparison (ε : R →+* K) (e : R →+* D) : Prop :=
  ∀ {A : Type u} {B : Type v} [Fintype A] [Fintype B] (T : A → B → R),
    finrank D ((B → D) ⧸ (equations e T).range) ≤
    finrank K ((B → K) ⧸ (equations ε T).range)

/-- The associated finite-matrix rank inequality of Section 4.2. -/
def MatrixRankComparison (ε : R →+* K) (e : R →+* D) : Prop :=
  ∀ {A : Type u} {B : Type v} [Fintype A] [Fintype B] (T : A → B → R),
    finrank K (equations ε T).range ≤ finrank D (equations e T).range

theorem matrixRankComparison_of_cokernelComparison
    {ε : R →+* K} {e : R →+* D} (h : CokernelComparison.{u,v} ε e) :
    MatrixRankComparison.{u,v} ε e := by
  intro A B _ _ T
  have he := (equations e T).range.finrank_quotient_add_finrank
  have hε := (equations ε T).range.finrank_quotient_add_finrank
  rw [finrank_pi] at he hε
  have hc := h T
  omega

/-- Rank-nullity reverses the inequality for kernels. -/
theorem finite_kernel_comparison {ε : R →+* K} {e : R →+* D}
    (h : MatrixRankComparison.{u,v} ε e) [Fintype I] [Fintype J] (T : I → J → R) :
    finrank D (equations e T).ker ≤ finrank K (equations ε T).ker := by
  have he := (equations e T).finrank_range_add_finrank_ker
  have hε := (equations ε T).finrank_range_add_finrank_ker
  rw [finrank_finsupp_self] at he hε
  have hr := h T
  omega

/-- Keep all coordinates and test only finitely many equations. -/
def tested (e : R →+* D) (T : I → J → R) (t : Finset J) : Submodule D (I →₀ D) :=
  (equations e (fun i (j : t) => T i j)).ker

theorem mem_tested {e : R →+* D} {T : I → J → R} {t : Finset J} {x : I →₀ D} :
    x ∈ tested e T t ↔ ∀ j ∈ t, equations e T x j = 0 := by
  rw [tested, LinearMap.mem_ker]
  exact ⟨fun h j hj => congrFun h ⟨j, hj⟩, fun h => funext fun j => h j j.property⟩

theorem ker_le_tested (e : R →+* D) (T : I → J → R) (t : Finset J) :
    (equations e T).ker ≤ tested e T t := by
  intro x hx
  exact mem_tested.mpr (fun j _ => congrFun (LinearMap.mem_ker.mp hx) j)

/-- On a finite set of coordinates, finitely many of the equations
already cut out the entire common kernel. Minimize the dimension, then
show that appending any further test leaves the subspace unchanged. -/
theorem exists_finite_tests [Fintype I] (e : R →+* D) (T : I → J → R) :
    ∃ t : Finset J, tested e T t = (equations e T).ker := by
  classical
  let P := fun n : ℕ => ∃ t : Finset J, finrank D (tested e T t) = n
  have hP : ∃ n, P n := ⟨_, ∅, rfl⟩
  obtain ⟨t, ht⟩ := Nat.find_spec hP
  refine ⟨t, le_antisymm ?_ (ker_le_tested e T t)⟩
  intro x hx
  apply LinearMap.mem_ker.mpr
  funext j
  have hle : tested e T (insert j t) ≤ tested e T t := by
    intro y hy
    exact mem_tested.mpr fun l hl => mem_tested.mp hy l (Finset.mem_insert_of_mem hl)
  have heq : tested e T (insert j t) = tested e T t := by
    apply Submodule.eq_of_le_of_finrank_le hle
    rw [ht]
    exact Nat.find_min' hP ⟨insert j t, rfl⟩
  rw [← heq] at hx
  exact mem_tested.mp hx j (Finset.mem_insert_self _ _)

/-- Only the augmented equations need to be reduced to a finite
family. The full division-ring kernel lies inside its finite test. -/
theorem kernel_comparison_finite_basis [Fintype I]
    {ε : R →+* K} {e : R →+* D} (h : MatrixRankComparison.{u,v} ε e)
    (T : I → J → R) :
    finrank D (equations e T).ker ≤ finrank K (equations ε T).ker := by
  obtain ⟨t, ht⟩ := exists_finite_tests ε T
  rw [← ht]
  exact (Submodule.finrank_mono (ker_le_tested e T t)).trans
    (finite_kernel_comparison h (fun i (j : t) => T i j))

/-- Restrict the input to a finite set of free basis vectors. -/
def block (T : I → J → R) (s : Finset I) : s → J → R :=
  fun i => T i

theorem equations_block (e : R →+* D) (T : I → J → R) (s : Finset I) (x : s →₀ D) :
    equations e T (Finsupp.lmapDomain D D (fun i : s => (i : I)) x) =
      equations e (block T s) x := by
  funext j
  exact DFunLike.congr_fun (Finsupp.linearCombination_comp_lmapDomain D
    (v' := fun i => e (T i j)) (fun i : s => (i : I))) x

/-- Extension by zero takes the kernel on a block into the full kernel. -/
def kernelLift (e : R →+* D) (T : I → J → R) (s : Finset I) :
    (equations e (block T s)).ker →ₗ[D] (equations e T).ker :=
  (Finsupp.lmapDomain D D (fun i : s => (i : I))).restrict (by
    intro x hx
    rw [LinearMap.mem_ker, equations_block]
    exact LinearMap.mem_ker.mp hx)

theorem kernelLift_injective (e : R →+* D) (T : I → J → R) (s : Finset I) :
    Function.Injective (kernelLift e T s) := by
  intro x y h
  exact Subtype.ext (Finsupp.mapDomain_injective (f := fun i : s => (i : I))
    Subtype.val_injective (congrArg Subtype.val h))

theorem exists_kernelLift (e : R →+* D) (T : I → J → R) (s : Finset I)
    (x : (equations e T).ker) (hx : x.val.support ⊆ s) :
    ∃ y, kernelLift e T s y = x := by
  have hr : (Finsupp.lmapDomain D D (fun i : s => (i : I))).range =
      Finsupp.supported D D (s : Set I) := by
    rw [LinearMap.range_eq_map, ← Finsupp.supported_univ, Finsupp.lmapDomain_supported]
    congr 1
    ext i
    exact ⟨fun ⟨j, _, h⟩ => h ▸ j.property, fun hi => ⟨⟨i, hi⟩, trivial, rfl⟩⟩
  have hm := (Finsupp.mem_supported D x.val (s := (s : Set I))).mpr hx
  rw [← hr] at hm
  obtain ⟨y, hy⟩ := hm
  have hyk : y ∈ (equations e (block T s)).ker := by
    rw [LinearMap.mem_ker, ← equations_block, hy]
    exact x.property
  exact ⟨⟨y, hyk⟩, Subtype.ext hy⟩

/-- The entire common-kernel dimension inequality. Any hypothetical
r + 1 independent vectors have finite total support, so they lift to
one block, where finite rank comparison and rank-nullity apply. -/
theorem common_kernel_rank_le {ε : R →+* K} {e : R →+* D}
    (h : MatrixRankComparison.{u,v} ε e) (T : I → J → R)
    {r : ℕ} (hr : Module.rank K (equations ε T).ker ≤ r) :
    Module.rank D (equations e T).ker ≤ r := by
  classical
  have bound (s : Finset I) : finrank D (equations e (block T s)).ker ≤ r := by
    apply (kernel_comparison_finite_basis h (block T s)).trans
    have hi := (kernelLift ε T s).rank_le_of_injective (kernelLift_injective ε T s)
    rw [← finrank_eq_rank] at hi
    exact Nat.cast_le.mp (hi.trans hr)
  by_contra hbad
  have hsucc : ↑(r+1) ≤ Module.rank D (equations e T).ker := by
    rw [Nat.cast_succ, ← Cardinal.succ_natCast, Order.succ_le_iff]
    exact lt_of_not_ge hbad
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank hsucc
  let s := Finset.univ.biUnion fun i => (f i).val.support
  have hs (i : Fin (r+1)) : (f i).val.support ⊆ s :=
    fun _ hj => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hj⟩
  choose g hg using fun i => exists_kernelLift e T s (f i) (hs i)
  have hg' : LinearIndependent D g := by
    apply LinearIndependent.of_comp (kernelLift e T s)
    rw [show ⇑(kernelLift e T s) ∘ g = f from funext hg]
    exact hf
  have hcard := hg'.fintype_card_le_finrank.trans (bound s)
  rw [Fintype.card_fin] at hcard
  exact Nat.not_succ_le_self _ hcard

/-! ## From a family of functionals on the free module -/

/-- The entry indexed by i,j is the value of the j-th form on the
i-th basis vector, with no choice of a basis for the target. -/
def entries (U : J → (I →₀ R) →ₗ[R] R) : I → J → R :=
  fun i j => U j (Finsupp.single i 1)

/-- Extend the coefficients of a single functional to the division ring. -/
def extendForm (e : R →+* D) (b : (I →₀ R) →ₗ[R] R) : (I →₀ D) →ₗ[D] D :=
  Finsupp.linearCombination D fun i => e (b (Finsupp.single i 1))

theorem extendForm_mapRange (e : R →+* D) (b : (I →₀ R) →ₗ[R] R) (x : I →₀ R) :
    extendForm e b (x.mapRange e (map_zero e)) = e (b x) := by
  rw [extendForm, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (fun i => zero_smul D (e (b (Finsupp.single i 1))))]
  conv_rhs => rw [← Finsupp.sum_single x, map_finsuppSum, map_finsuppSum]
  apply Finsupp.sum_congr
  intro i _
  rw [smul_eq_mul, ← map_mul, ← smul_eq_mul, ← map_smul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

/-- In particular, all vectors d(a) killed by the original forms
belong to the extended kernel. -/
theorem mapRange_mem_ker (e : R →+* D) (U : J → (I →₀ R) →ₗ[R] R) (x : I →₀ R)
    (hx : ∀ j, U j x = 0) :
    x.mapRange e (map_zero e) ∈ (equations e (entries U)).ker := by
  apply LinearMap.mem_ker.mpr
  funext j
  change extendForm e (U j) (x.mapRange e (map_zero e)) = 0
  rw [extendForm_mapRange, hx j, map_zero]

theorem extendForm_eq_of_basis (ε : R →+* K) (b : (I →₀ R) →ₗ[R] R)
    (f : (I →₀ K) →ₗ[K] K)
    (h : ∀ i, ε (b (Finsupp.single i 1)) = f (Finsupp.single i 1)) :
    extendForm ε b = f := by
  apply Finsupp.lhom_ext
  intro i a
  rw [extendForm, Finsupp.linearCombination_single, h i, ← map_smul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

/-- Adjoin the coordinates of the complementary projection as additional
forms. Here P is the augmented projective summand, π its projection and
σ its inclusion. On the common kernel the identity equals σπ, so π embeds
that kernel into the kernel of the original augmented functionals H.
For the upper bound the reverse identity πσ = 1 is unnecessary. -/
theorem augmented_kernel_of_projection {P : Type*} [AddCommGroup P] [Module K P]
    (ε : R →+* K) (U : (J ⊕ I) → (I →₀ R) →ₗ[R] R)
    (π : (I →₀ K) →ₗ[K] P) (σ : P →ₗ[K] (I →₀ K)) (H : J → P →ₗ[K] K)
    (hH : ∀ i j, ε (entries U i (.inl j)) = H j (π (Finsupp.single i 1)))
    (hπ : ∀ i l, ε (entries U i (.inr l)) =
        ((Finsupp.single i 1 : I →₀ K) - σ (π (Finsupp.single i 1))) l)
    {r : ℕ} (hr : Module.rank K (LinearMap.pi H).ker ≤ r) :
    Module.rank K (equations ε (entries U)).ker ≤ r := by
  let W := (equations ε (entries U)).ker
  have vanish (x : I →₀ K) (hx : x ∈ W) (j : J ⊕ I) : extendForm ε (U j) x = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) j
  have hmaps : ∀ x ∈ W, π x ∈ (LinearMap.pi H).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    funext j
    change ((H j).comp π) x = 0
    rw [← extendForm_eq_of_basis ε (U (.inl j)) ((H j).comp π) (fun i => hH i j)]
    exact vanish x hx (.inl j)
  have fix (x : I →₀ K) (hx : x ∈ W) : x = σ (π x) := by
    apply Finsupp.ext
    intro l
    let f : (I →₀ K) →ₗ[K] K := (Finsupp.lapply l).comp (LinearMap.id - σ.comp π)
    have hzero := vanish x hx (.inr l)
    rw [extendForm_eq_of_basis ε (U (.inr l)) f (fun i => hπ i l)] at hzero
    exact sub_eq_zero.mp hzero
  have hinj : Function.Injective (π.restrict hmaps) := by
    intro x y h
    have he : π x.val = π y.val := congrArg Subtype.val h
    apply Subtype.ext
    exact (fix x.val x.property).trans
      ((congrArg σ he).trans (fix y.val y.property).symm)
  have hle := (π.restrict hmaps).lift_rank_le_of_injective hinj
  have hle' := hle.trans (Cardinal.lift_le.mpr hr)
  rw [Cardinal.lift_natCast] at hle'
  simpa using hle'

/-- The finite-generation conclusion, now using only the augmented
rank estimate on the free module together with the finite-presentation
comparison. In particular the division-ring kernel and its support are
constructed, rather than supplied as additional inputs. -/
theorem containment_of_augmented_kernel
    {k G P : Type*} [Field k] [Group G] [Group P]
    (A : Subgroup G) (ρ : G →* P) (d : G → (I →₀ MonoidAlgebra k P))
    (b : (I →₀ MonoidAlgebra k P) →ₗ[MonoidAlgebra k P] MonoidAlgebra k P)
    (ha : ∀ i, augmentation (b (Finsupp.single i 1)) = 0)
    (hb : ∀ g, b (d g) = MonoidAlgebra.of k P (ρ g) - 1)
    (e : MonoidAlgebra k P →+* D) (he : Function.Injective e)
    (hc : CokernelComparison.{u,v} (augmentation (k := k) (P := P)).toRingHom e)
    (U : J → (I →₀ MonoidAlgebra k P) →ₗ[MonoidAlgebra k P] MonoidAlgebra k P)
    (hU : ∀ a ∈ A, ∀ j, U j (d a) = 0)
    {r : ℕ} (hr : Module.rank k
        (equations (augmentation (k := k) (P := P)).toRingHom (entries U)).ker ≤ r) :
    ∃ L : Subgroup P, L.FG ∧ A.map ρ ≤ L :=
  finite_generation_containment A ρ d b ha hb e he _
    (common_kernel_rank_le (matrixRankComparison_of_cokernelComparison hc) _ hr)
    (fun a haA => mapRange_mem_ker e U (d a) (hU a haA))

/-- Evaluate the rank-one relation on a submodule and ambient forms. -/
theorem rank_one_submodule_relation {M : Type*} [AddCommGroup M] [Module D M]
    (W : Submodule D M) (hd : Module.rank D W ≤ 1) (b p : M →ₗ[D] D)
    (x y : M) (hx : x ∈ W) (hy : y ∈ W) (hb : b x ≠ 0) :
    p y = b y * (b x)⁻¹ * p x := by
  let _ : Module.Free D W := Module.Free.of_basis (Module.Basis.ofVectorSpace D W)
  have hr := rank_one_relation (D := D) (V := ↥W) hd (b.comp W.subtype)
    (p.comp W.subtype) ⟨x, hx⟩ ⟨y, hy⟩ (by
      simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using hb)
  simpa only [LinearMap.comp_apply, Submodule.subtype_apply] using hr

/-- With augmented kernel of dimension at most one, every coordinate
of y is determined by the same left multiplier and the corresponding
coordinate of x. This is the input for the Laurent argument of Rank.lean. -/
theorem coordinate_relation_of_augmented_kernel
    {ε : R →+* K} {e : R →+* D} (hc : CokernelComparison.{u,v} ε e)
    (U : J → (I →₀ R) →ₗ[R] R)
    (hr : Module.rank K (equations ε (entries U)).ker ≤ 1)
    (b : (I →₀ R) →ₗ[R] R) (x y : I →₀ R)
    (hx : ∀ j, U j x = 0) (hy : ∀ j, U j y = 0) (hb : e (b x) ≠ 0) (i : I) :
    e (y i) = e (b y) * (e (b x))⁻¹ * e (x i) := by
  have hd : Module.rank D (equations e (entries U)).ker ≤ 1 := by
    simpa only [Nat.cast_one] using common_kernel_rank_le (matrixRankComparison_of_cokernelComparison hc)
      (entries U) (r := 1) (by simpa only [Nat.cast_one] using hr)
  have hb' : extendForm e b (x.mapRange e (map_zero e)) ≠ 0 := by
    rw [extendForm_mapRange]
    exact hb
  have hrel := rank_one_submodule_relation (equations e (entries U)).ker hd (extendForm e b)
    (Finsupp.lapply i) (x.mapRange e (map_zero e)) (y.mapRange e (map_zero e))
    (mapRange_mem_ker e U x hx) (mapRange_mem_ker e U y hy) hb'
  simpa only [extendForm_mapRange, Finsupp.lapply_apply, Finsupp.mapRange_apply] using hrel

end

end Quadrisecants.Rank
