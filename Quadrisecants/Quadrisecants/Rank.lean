import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# The finite Laurent coefficient argument in Section 4

All sums below are finite, indexed by the integers. Terms are written with
their coefficients on the right. The ambient division ring need not commute.
The independence of the powers over the coefficient subring is a hypothesis.
-/

namespace Quadrisecants.Rank

noncomputable section

section Telescoping

variable {A : Type*} [AddCommGroup A]

/-- Change the exponent of each term from j to j+1. -/
def shift (c : ℤ →₀ A) : ℤ →₀ A :=
  c.embDomain (Equiv.addRight (1 : ℤ)).toEmbedding

theorem shift_apply (c : ℤ →₀ A) (j : ℤ) : shift c j = c (j - 1) := by
  have h := Finsupp.embDomain_apply_self
    (Equiv.addRight (1 : ℤ)).toEmbedding c (j - 1)
  change shift c (j - 1 + 1) = _ at h
  rwa [sub_add_cancel] at h

/-- A finite difference of finitely supported coefficients sums to zero,
including when the support crosses the origin or has gaps. -/
theorem telescope (x c : ℤ →₀ A) (hx : ∀ j, x j = c (j - 1) - c j) :
    x.sum (fun _ a => a) = 0 := by
  have he : x = shift c - c := by
    apply Finsupp.ext
    intro j
    rw [Finsupp.sub_apply, shift_apply, hx]
  rw [he, Finsupp.sum_sub_index (fun _ _ _ => rfl), shift,
      Finsupp.sum_embDomain, sub_self]

end Telescoping

variable {D : Type*} [DivisionRing D]

/-- Sum the terms m^j X_j without commuting coefficients past m. -/
def evalRight (m : D) (x : ℤ →₀ D) : D := x.sum fun j a => m ^ j * a

theorem evalRight_sub (m : D) (x y : ℤ →₀ D) :
    evalRight m (x - y) = evalRight m x - evalRight m y :=
  Finsupp.sum_sub_index (fun j a b => mul_sub (m ^ j) a b)

theorem evalRight_shift {m : D} (hm : m ≠ 0) (c : ℤ →₀ D) :
    evalRight m (shift c) = m * evalRight m c := by
  unfold evalRight shift
  rw [Finsupp.sum_embDomain, Finsupp.mul_sum]
  apply Finsupp.sum_congr
  intro j _
  change m ^ (j + 1) * c j = _
  rw [add_comm j, zpow_add₀ hm, zpow_one, mul_assoc]

/-- The right-linear independence used in the paper, expressed using
finitely supported coefficients in the given subring. -/
def PowersIndependent (S : Subring D) (m : D) : Prop :=
  ∀ z : ℤ →₀ D, (∀ j, z j ∈ S) → evalRight m z = 0 → z = 0

/-- The polynomial equation X = (m - 1) C determines each coefficient of X. -/
theorem difference_coefficients {S : Subring D} {m : D} (hm : m ≠ 0)
    (hind : PowersIndependent S m) {x c : ℤ →₀ D}
    (hx : ∀ j, x j ∈ S) (hc : ∀ j, c j ∈ S)
    (he : evalRight m x = (m - 1) * evalRight m c) :
    ∀ j, x j = c (j - 1) - c j := by
  have hz : x - (shift c - c) = 0 := by
    apply hind
    · intro j
      rw [Finsupp.sub_apply, Finsupp.sub_apply, shift_apply]
      exact S.sub_mem (hx j) (S.sub_mem (hc _) (hc j))
    · rw [evalRight_sub, evalRight_sub, evalRight_shift hm, he,
          sub_mul, one_mul, sub_self]
  intro j
  rw [sub_eq_zero.mp hz, Finsupp.sub_apply, shift_apply]

/-- The finite right expansion after multiplication on the left by a.
For the application a = (n - 1)⁻¹. -/
theorem left_expansion {S : Subring D} {m : D} (hm : m ≠ 0)
    (hnorm : ∀ j : ℤ, ∀ a ∈ S, (m ^ j)⁻¹ * a * m ^ j ∈ S)
    {a : D} (ha : a ∈ S) {y : ℤ →₀ D} (hy : ∀ j, y j ∈ S) :
    ∃ c : ℤ →₀ D, (∀ j, c j ∈ S) ∧ evalRight m c = a * evalRight m y := by
  let f : ℤ → D := fun j => ((m ^ j)⁻¹ * a * m ^ j) * y j
  have hf : ∀ j, f j ≠ 0 → j ∈ y.support := by
    intro j h
    apply Finsupp.mem_support_iff.mpr
    intro hj
    apply h
    simp only [f, hj, mul_zero]
  refine ⟨Finsupp.onFinset y.support f hf, fun j => S.mul_mem (hnorm j a ha) (hy j), ?_⟩
  unfold evalRight
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _
        (fun _ _ => mul_zero _), Finsupp.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change m ^ j * (((m ^ j)⁻¹ * a * m ^ j) * y j) = a * (m ^ j * y j)
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel_left₀ (zpow_ne_zero j hm), mul_assoc]

/-- The obstruction to a nonidentity linking-zero element, starting at
the coordinate relation forced by the rank bound. -/
theorem coordinate_rigidity {S : Subring D} {m n : D} (hm : m ≠ 0) (hm1 : m ≠ 1)
    (hind : PowersIndependent S m)
    (hnorm : ∀ j : ℤ, ∀ a ∈ S, (m ^ j)⁻¹ * a * m ^ j ∈ S)
    (hinv : ∀ a ∈ S, a⁻¹ ∈ S) (hn : n ∈ S)
    {x y : ℤ →₀ D} (hx : ∀ j, x j ∈ S) (hy : ∀ j, y j ∈ S)
    (hne : x.sum (fun _ a => a) ≠ 0)
    (hrel : evalRight m y = (n - 1) * (m - 1)⁻¹ * evalRight m x) : n = 1 := by
  by_contra hn1
  obtain ⟨c, hc, he⟩ := left_expansion hm hnorm (hinv _ (S.sub_mem hn S.one_mem)) hy
  have hxc : evalRight m x = (m - 1) * evalRight m c := by
    rw [he, hrel, mul_assoc (n - 1), inv_mul_cancel_left₀ (sub_ne_zero.mpr hn1),
        mul_inv_cancel_left₀ (sub_ne_zero.mpr hm1)]
  exact hne (telescope x c (difference_coefficients hm hind hx hc hxc))

section CommonKernel

variable {V : Type*} [AddCommGroup V] [Module D V] [Module.Free D V]

/-- In a common kernel of dimension at most one, the ratio obtained
from b controls every other linear coordinate. -/
theorem rank_one_relation (h : Module.rank D V ≤ 1) (b p : V →ₗ[D] D)
    (u v : V) (hu : b u ≠ 0) : p v = b v * (b u)⁻¹ * p u := by
  obtain ⟨w, hw⟩ := rank_le_one_iff.mp h
  obtain ⟨r, hr⟩ := hw u
  obtain ⟨s, hs⟩ := hw v
  have hr0 : r ≠ 0 := by
    intro h0
    apply hu
    rw [← hr, h0, zero_smul, map_zero]
  have hv : v = (s * r⁻¹) • u := by
    rw [← hr, ← mul_smul, mul_assoc, inv_mul_cancel₀ hr0, mul_one, hs]
  rw [hv, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_inv_cancel_right₀ hu]

/-- The coefficient sum in the division ring is nonzero when its
preimage has nonzero augmentation. No augmentation of D is needed. -/
theorem sum_ne_zero_of_augmentation {R U : Type*} [Ring R] [Ring U]
    (ι : R →+* D) (hi : Function.Injective ι) (ε : R →+* U) (x : ℤ →₀ R)
    (h : x.sum (fun _ a => ε a) ≠ 0) :
    (x.mapRange ι (map_zero ι)).sum (fun _ a => a) ≠ 0 := by
  rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  intro hz
  have he : x.sum (fun _ a => a) = 0 := by
    apply hi
    rw [map_zero, Finsupp.sum, map_sum]
    exact hz
  apply h
  rw [Finsupp.sum, ← map_sum]
  exact (congrArg ε he).trans (map_zero ε)

/-- Injectivity on the image group H, conditional on the dimension bound
for the common kernel V, a coordinate with nonzero augmented value at m,
and the algebraic properties of the coefficient division subring S.
Here ρ embeds H into the multiplicative monoid of D. -/
theorem linking_injective {H R U : Type*} [Group H] [Ring R] [Ring U]
    (link : H → ℤ) (hlink : ∀ g h, link (g / h) = link g - link h)
    (m : H) (hm : link m = 1)
    (ρ : H →* D) (hrho : Function.Injective ρ)
    (S : Subring D) (hinv : ∀ a ∈ S, a⁻¹ ∈ S)
    (hker : ∀ g, link g = 0 → ρ g ∈ S)
    (hnorm : ∀ j : ℤ, ∀ a ∈ S, (ρ m ^ j)⁻¹ * a * ρ m ^ j ∈ S)
    (hind : PowersIndependent S (ρ m))
    (hV : Module.rank D V ≤ 1) (d : H → V) (b p : V →ₗ[D] D)
    (hb : ∀ g, b (d g) = ρ g - 1)
    (ι : R →+* D) (hi : Function.Injective ι) (ε : R →+* U)
    (X : H → (ℤ →₀ R)) (hX : ∀ g j, ι (X g j) ∈ S)
    (hp : ∀ g, p (d g) = evalRight (ρ m) ((X g).mapRange ι (map_zero ι)))
    (haug : (X m).sum (fun _ a => ε a) ≠ 0) :
    Function.Injective link := by
  have hm0 : ρ m ≠ 0 := by
    intro h
    have bad := map_mul ρ m m⁻¹
    rw [mul_inv_cancel, map_one, h, zero_mul] at bad
    exact one_ne_zero bad
  have hm1 : ρ m ≠ 1 := by
    intro h
    have he := hrho (h.trans (map_one ρ).symm)
    have hzero := hlink m m
    rw [div_eq_mul_inv, mul_inv_cancel, sub_self] at hzero
    rw [he, hzero] at hm
    exact zero_ne_one hm
  have hbm : b (d m) ≠ 0 := by
    rw [hb]
    exact sub_ne_zero.mpr hm1
  intro g h he
  let n := g / h
  have hn : link n = 0 := by rw [hlink, he, sub_self]
  have hrel := rank_one_relation hV b p (d m) (d n) hbm
  rw [hp, hp, hb, hb] at hrel
  have hone : ρ n = 1 := coordinate_rigidity hm0 hm1 hind hnorm hinv
    (hker n hn) (hX m) (hX n) (sum_ne_zero_of_augmentation ι hi ε (X m) haug) hrel
  exact div_eq_one.mp (hrho (hone.trans (map_one ρ).symm))

end CommonKernel

end

end Quadrisecants.Rank
