import Quadrisecants.LiftedSplitGrid

/-!
# Degree on a cubical subcomplex

Every finite two-cycle on the entire grid has a unique finite filling.
Restrict the coefficients of that filling to the excluded cubes. These
coefficients agree across missing faces and determine the homology
class. The computation works with any abelian coefficient group.
-/

namespace Quadrisecants.LiftedSplit.Grid
noncomputable section

variable {M : Type*} [AddCommGroup M]

theorem boundary_injective : Function.Injective (boundaryOver (M := M) ℤ) := by
  suffices aux : ∀ v : Cube →₀ M, boundaryOver ℤ v = 0 → v = 0 by
    intro v w h
    exact sub_eq_zero.mp (aux (v-w) (by rw [map_sub, h, sub_self]))
  intro v hv
  obtain ⟨m,hm⟩ := (v.support.finite_toSet.image Prod.fst).bddBelow
  apply Finsupp.ext
  rintro ⟨i,j,k⟩
  refine vanishes (n := -m) (fun a => v (a,j,k)) ?_ ?_ i
  · intro a
    exact sub_eq_zero.mp (DFunLike.congr_fun hv (Axis.x,a,j,k))
  · intro a ha
    apply Finsupp.notMem_support_iff.mp
    intro h
    have : m ≤ a := hm ⟨(a,j,k),h,rfl⟩
    omega

theorem closed_boundary (v : Cube →₀ M) : Closed (boundaryOver ℤ v) := by
  constructor
  · intro i j k
    change (v (i,j,k) - v (i-1,j,k)) - (v (i,j-1,k) - v (i-1,j-1,k)) =
      (v (i,j,k) - v (i,j-1,k)) - (v (i-1,j,k) - v (i-1,j-1,k))
    exact sub_sub_sub_comm _ _ _ _
  · intro i j k
    change (v (i,j,k) - v (i-1,j,k)) - (v (i,j,k-1) - v (i-1,j,k-1)) =
      (v (i,j,k) - v (i,j,k-1)) - (v (i-1,j,k) - v (i-1,j,k-1))
    exact sub_sub_sub_comm _ _ _ _

theorem closed_iff (x : Face →₀ M) : Closed x ↔ x ∈ (boundaryOver ℤ).range := by
  refine ⟨fill, ?_⟩
  rintro ⟨v,rfl⟩
  exact closed_boundary _

structure Region where
  faces : Set Face
  cubes : Set Cube
  sides : ∀ f, f.2 ∈ cubes ∨ below f ∈ cubes → f ∈ faces

namespace Region
variable (K : Region)

def cycles (M : Type*) [AddCommGroup M] : Submodule ℤ (Face →₀ M) :=
  (boundaryOver ℤ).range ⊓ Finsupp.supported M ℤ K.faces

theorem mem_cycles (x : Face →₀ M) :
    x ∈ K.cycles M ↔ Closed x ∧ ∀ f ∉ K.faces, x f = 0 := by
  rw [cycles, Submodule.mem_inf, ← closed_iff, Finsupp.mem_supported]
  refine and_congr_right fun _ => ⟨fun h f hf => Finsupp.notMem_support_iff.mp
    (fun h' => hf (h h')), ?_⟩
  intro h f hf
  exact by_contra fun hn => Finsupp.mem_support_iff.mp hf (h f hn)

def functions (M : Type*) [AddCommGroup M] : Submodule ℤ (Cube →₀ M) where
  carrier := {v | (∀ c ∈ K.cubes, v c = 0) ∧ ∀ f ∉ K.faces, v f.2 = v (below f)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  add_mem' := by
    intro v w hv hw
    exact ⟨fun c hc => by rw [Finsupp.add_apply, hv.1 c hc, hw.1 c hc, add_zero],
      fun f hf => by rw [Finsupp.add_apply, Finsupp.add_apply, hv.2 f hf, hw.2 f hf]⟩
  smul_mem' := by
    intro a v hv
    exact ⟨fun c hc => by rw [Finsupp.smul_apply, hv.1 c hc, smul_zero],
      fun f hf => by rw [Finsupp.smul_apply, Finsupp.smul_apply, hv.2 f hf]⟩

def filling : K.cycles M →ₗ[ℤ] (Cube →₀ M) where
  toFun x := Classical.choose x.property.1
  map_add' x y := by
    apply boundary_injective
    rw [map_add, Classical.choose_spec x.property.1, Classical.choose_spec y.property.1]
    exact Classical.choose_spec (x+y).property.1
  map_smul' a x := by
    apply boundary_injective
    rw [map_smul, Classical.choose_spec x.property.1]
    exact Classical.choose_spec (a • x).property.1

theorem fills (x : K.cycles M) : boundaryOver ℤ (K.filling x) = x.val :=
  Classical.choose_spec x.property.1

open Classical in
def degree : K.cycles M →ₗ[ℤ] K.functions M where
  toFun x := ⟨(K.filling x).filter (· ∉ K.cubes), by
    refine ⟨fun c hc => Finsupp.filter_apply_neg _ _ (not_not.mpr hc), ?_⟩
    intro f hf
    have h₁ : f.2 ∉ K.cubes := fun h => hf (K.sides f (Or.inl h))
    have h₂ : below f ∉ K.cubes := fun h => hf (K.sides f (Or.inr h))
    rw [Finsupp.filter_apply_pos (· ∉ K.cubes) _ h₁,
      Finsupp.filter_apply_pos (· ∉ K.cubes) _ h₂]
    apply sub_eq_zero.mp
    change boundaryOver ℤ (K.filling x) f = 0
    rw [K.fills]
    exact ((K.mem_cycles _).mp x.property).2 f hf⟩
  map_add' x y := by
    apply Subtype.ext
    change (K.filling (x+y)).filter (· ∉ K.cubes) = _
    rw [map_add, Finsupp.filter_add]
    rfl
  map_smul' a x := by
    apply Subtype.ext
    change (K.filling (a • x)).filter (· ∉ K.cubes) = _
    rw [map_smul, Finsupp.filter_smul]
    rfl

open Classical in
theorem degree_apply (x : K.cycles M) {c : Cube} (hc : c ∉ K.cubes) :
    (K.degree x).val c = K.filling x c :=
  Finsupp.filter_apply_pos _ _ hc

theorem degree_surjective : Function.Surjective (K.degree (M := M)) := by
  intro v
  have mem : boundaryOver ℤ v.val ∈ K.cycles M := by
    apply (K.mem_cycles _).mpr
    exact ⟨closed_boundary _, fun f hf => sub_eq_zero.mpr (v.property.2 f hf)⟩
  let x : K.cycles M := ⟨_,mem⟩
  have hx : K.filling x = v.val := boundary_injective (K.fills x)
  refine ⟨x, Subtype.ext (Finsupp.ext fun c => ?_)⟩
  by_cases hc : c ∈ K.cubes
  · exact ((K.degree x).property.1 c hc).trans (v.property.1 c hc).symm
  · rw [K.degree_apply x hc, hx]

/-- The kernel is exactly the boundary subgroup from cubes of K. -/
theorem degree_zero_iff (x : K.cycles M) :
    K.degree x = 0 ↔ ∃ v ∈ Finsupp.supported M ℤ K.cubes, boundaryOver ℤ v = x.val := by
  constructor
  · intro h
    refine ⟨K.filling x, (Finsupp.mem_supported ℤ _).mpr ?_, K.fills x⟩
    intro c hc
    by_contra hn
    apply Finsupp.mem_support_iff.mp hc
    rw [← K.degree_apply x hn, h]
    rfl
  · rintro ⟨v,hv,e⟩
    have he : K.filling x = v := boundary_injective ((K.fills x).trans e.symm)
    apply Subtype.ext
    apply Finsupp.ext
    intro c
    by_cases hc : c ∈ K.cubes
    · exact (K.degree x).property.1 c hc
    · rw [K.degree_apply x hc, he]
      exact Finsupp.notMem_support_iff.mp fun h => hc ((Finsupp.mem_supported ℤ _).mp hv h)

abbrev H₂ (M : Type*) [AddCommGroup M] := K.cycles M ⧸ (K.degree (M := M)).ker

def degreeEquiv : K.H₂ M ≃ₗ[ℤ] K.functions M :=
  LinearMap.quotKerEquivOfSurjective K.degree K.degree_surjective

theorem degreeEquiv_mk (x : K.cycles M) :
    K.degreeEquiv ((K.degree (M := M)).ker.mkQ x) = K.degree x :=
  LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

/-- Naturality for subdivision or inclusion. On each finer excluded
cube the coefficient is copied from its coarser parent. -/
theorem degree_transfer (L : Region) (facesMap : (Face →₀ M) → (Face →₀ M))
    (cubesMap : (Cube →₀ M) → (Cube →₀ M))
    (comm : ∀ v, boundaryOver ℤ (cubesMap v) = facesMap (boundaryOver ℤ v))
    (x : K.cycles M) (y : L.cycles M) (eq : facesMap x.val = y.val)
    {a b : Cube} (ha : a ∉ K.cubes) (hb : b ∉ L.cubes) (copy : ∀ v, cubesMap v b = v a) :
    (L.degree y).val b = (K.degree x).val a := by
  have h : L.filling y = cubesMap (K.filling x) := by
    apply boundary_injective
    rw [comm, L.fills, K.fills, eq]
  rw [L.degree_apply y hb, K.degree_apply x ha, h, copy]

end Region
end
end Quadrisecants.LiftedSplit.Grid
