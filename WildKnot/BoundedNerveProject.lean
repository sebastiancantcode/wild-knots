module

public import WildKnot.BoundedNerveCones
public import WildKnot.SingularFinite
public import WildKnot.BoundedCycleMap

@[expose] public section

/-!
# Finite representatives for completed cycles on a finite cover

Local edge contractions and reductions of overlap vertices suffice. First
correct the edge pieces by chains on the overlaps, making each boundary
supported on the finitely many chosen vertices. Contract the corrected
pieces locally. The remaining cycle is supported on a fixed finite set of
edges. All operations have bounded loss and preserve finite support.
-/

namespace WildKnot.Chains.Cells.Part
open Nerve Partition
noncomputable section

variable {D : Cells}

/-- All the identities for a cover are imposed on individual columns. -/
structure ConeCover (V : D.Part) where
  J : Type
  [finite : Fintype J]
  W : J → D.Part
  cover : ∀ e ∈ V.S₁, ∃ j, e ∈ (W j).S₁
  s : ℝ
  nonpos : s ≤ 0
  H : J → Operator D.w₁ D.w₂ s
  K : J → Operator D.w₀ D.w₁ s
  paths : J → J → Operator D.w₀ D.w₁ s
  roots : Set D.I₀
  roots_finite : roots.Finite
  support : ∀ i, ∀ x ∈ (W i).S₁, ∀ y, (H i).entry x y ≠ 0 → y ∈ V.S₂
  cones : ∀ i, ∀ x ∈ (W i).S₁,
    D.d₂.linear ((H i).linear (atom D.w₁ x)) +
      (K i).linear (D.d₁.linear (atom D.w₁ x)) = atom D.w₁ x
  both : ∀ i j, ∀ x ∈ (W i).S₀ ∩ (W j).S₀, ∀ y, (paths i j).entry x y ≠ 0 →
    y ∈ (W i).S₁ ∩ (W j).S₁
  reduce : ∀ i j, ∀ x ∈ (W i).S₀ ∩ (W j).S₀, ∀ y ∉ roots,
    (D.d₁.linear ((paths i j).linear (atom D.w₀ x))).val y = (atom D.w₀ x).val y

attribute [instance] ConeCover.finite

namespace ConeCover
variable {V : D.Part} (A : V.ConeCover)

def connector (i j : A.J) : space D.w₁ →ₗ[Coeff] space D.w₁ :=
  (A.paths i j).linear.comp ((pointPart A.W j).comp (D.d₁.linear.comp (edgePart A.W i)))

theorem connector_supported (i j : A.J) (x : space D.w₁) :
    A.connector i j x ∈ supported D.w₁ ((A.W i).S₁ ∩ (A.W j).S₁) :=
  (A.paths i j).maps_supported (A.both i j) (fragment A.W i j x).property

theorem reduced (i j : A.J) (x : space D.w₁) :
    pointPart A.W j (D.d₁.linear (edgePart A.W i x)) -
      D.d₁.linear (A.connector i j x) ∈ supported D.w₀ A.roots :=
  ((A.W i).inter (A.W j)).reduced_vertex A.roots (A.paths i j)
    (A.reduce i j) _ (fragment A.W i j x).property

def corrected (i : A.J) : space D.w₁ →ₗ[Coeff] space D.w₁ :=
  edgePart A.W i - (∑ j, A.connector i j) + (∑ j, A.connector j i)

theorem corrected_eval (i : A.J) (x : space D.w₁) :
    A.corrected i x = edgePart A.W i x - (∑ j, A.connector i j x) + ∑ j, A.connector j i x := by
  simp only [corrected,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.sum_apply]

theorem corrected_mem (i : A.J) (x : space D.w₁) :
    A.corrected i x ∈ supported D.w₁ (A.W i).S₁ := by
  rw [corrected_eval]
  exact correction_supported A.W x (fun i j => A.connector i j x)
    (fun i j => A.connector_supported i j x) i

theorem split (x : space D.w₁) (hx : x ∈ supported D.w₁ V.S₁) :
    ∑ i, edgePart A.W i x = x :=
  total D.w₁ (fun i => (A.W i).S₁) x
    (fun e he => A.cover e (by_contra fun h => he (hx e h)))

theorem corrected_total (x : space D.w₁) (hx : x ∈ supported D.w₁ V.S₁) :
    ∑ i, A.corrected i x = x := by
  simp only [corrected_eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,A.split x hx]
  rw [Finset.sum_comm (f := fun i j => A.connector i j x),sub_add_cancel]

theorem corrected_boundary (x : space D.w₁) (hx : x ∈ supported D.w₁ V.S₁)
    (hz : D.d₁.linear x = 0) (i : A.J) :
    D.d₁.linear (A.corrected i x) ∈ supported D.w₀ A.roots := by
  have ht : ∑ j, pointPart A.W j (D.d₁.linear (edgePart A.W i x)) =
      D.d₁.linear (edgePart A.W i x) :=
    total _ _ _ (fun k hk => ⟨i,by_contra fun h => hk (point_mem A.W x i k h)⟩)
  have ht' : ∑ j, pointPart A.W i (D.d₁.linear (edgePart A.W j x)) = 0 := by
    rw [← map_sum,← map_sum,A.split x hx,hz,map_zero]
  let S := supported D.w₀ A.roots
  have h := S.sub_mem (S.sum_mem (t := Finset.univ) (fun j _ => A.reduced i j x))
    (S.sum_mem (t := Finset.univ) (fun j _ => A.reduced j i x))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,ht,ht',zero_sub,sub_neg_eq_add] at h
  rw [corrected_eval,map_add,map_sub,map_sum,map_sum]
  exact h

def filling : space D.w₁ →ₗ[Coeff] space D.w₂ :=
  ∑ i, (A.H i).linear.comp (A.corrected i)

def edges : Set D.I₁ := ⋃ i, ⋃ j ∈ A.roots, Function.support ((A.K i).entry j)

theorem edges_finite : A.edges.Finite :=
  Set.finite_iUnion fun i => A.roots_finite.biUnion fun j _ => (A.K i).finite j

def residual : space D.w₁ →ₗ[Coeff] space D.w₁ :=
  LinearMap.id - D.d₂.linear.comp A.filling

/-- This projection onto finitely many coordinates agrees with the residual
on cycles. It is defined and bounded on all one-chains. -/
def project : space D.w₁ →ₗ[Coeff] space D.w₁ :=
  (supported D.w₁ A.edges).subtype.comp ((keep D.w₁ A.edges).comp A.residual)

theorem project_finite_range :
    ∃ E : Set D.I₁, E.Finite ∧ ∀ x, A.project x ∈ supported D.w₁ E :=
  ⟨A.edges,A.edges_finite,fun x => (keep D.w₁ A.edges (A.residual x)).property⟩

theorem residual_supported (x : space D.w₁) (hx : x ∈ supported D.w₁ V.S₁)
    (hz : D.d₁.linear x = 0) : A.residual x ∈ supported D.w₁ A.edges := by
  have hu (i : A.J) : A.corrected i x - D.d₂.linear ((A.H i).linear (A.corrected i x)) =
      (A.K i).linear (D.d₁.linear (A.corrected i x)) :=
    (eq_sub_of_add_eq' (cone_identity _ _ _ (A.cones i) _ (A.corrected_mem i x))).symm
  have e : A.residual x = ∑ i, (A.K i).linear (D.d₁.linear (A.corrected i x)) := by
    change x - D.d₂.linear (A.filling x) = _
    simp only [← hu,Finset.sum_sub_distrib,A.corrected_total x hx,filling,LinearMap.sum_apply,
      LinearMap.comp_apply,map_sum]
  rw [e]
  apply Submodule.sum_mem
  intro i _
  exact (A.K i).maps_supported
    (fun j hj k hk => Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion₂.mpr ⟨j,hj,hk⟩⟩)
    (A.corrected_boundary x hx hz i)

private theorem piece_finite {ι J : Type} {w : ι → ℝ} (U : J → Set ι) (i : J)
    {x : space w} (hx : x ∈ finSupp w) : piece w U i x ∈ finSupp w := by
  have hs : (Function.support x.val).Finite := hx
  apply hs.subset
  intro j hj
  change {k | owner U k = some i}.indicator x.val j ≠ 0 at hj
  by_cases he : owner U j = some i
  · rwa [Set.indicator_of_mem (show j ∈ {k | owner U k = some i} from he)] at hj
  · exact (hj (Set.indicator_of_notMem he _)).elim

theorem filling_finite (x : space D.w₁) (hx : x ∈ finSupp D.w₁) :
    A.filling x ∈ finSupp D.w₂ := by
  have h (i j : A.J) : A.connector i j x ∈ finSupp D.w₁ :=
    (A.paths i j).maps_finSupp (piece_finite (fun k => (A.W k).S₀) j
      (D.d₁.maps_finSupp (piece_finite (fun k => (A.W k).S₁) i hx)))
  rw [filling,LinearMap.sum_apply]
  refine (finSupp _).sum_mem (fun i _ => (A.H i).maps_finSupp ?_)
  rw [corrected_eval]
  exact (finSupp _).add_mem ((finSupp _).sub_mem (piece_finite (fun k => (A.W k).S₁) i hx)
    ((finSupp _).sum_mem (fun j _ => h i j))) ((finSupp _).sum_mem (fun j _ => h j i))

theorem project_cycle (x : space D.w₁) (hx : x ∈ supported D.w₁ V.S₁)
    (hz : D.d₁.linear x = 0) :
    ∃ y : space D.w₂, y ∈ supported D.w₂ V.S₂ ∧ D.d₂.linear y = x - A.project x ∧
      ((Function.support x.val).Finite → (Function.support y.val).Finite) := by
  refine ⟨A.filling x,?_,?_,A.filling_finite x⟩
  · rw [filling,LinearMap.sum_apply]
    exact (supported _ _).sum_mem (fun i _ =>
      (A.H i).maps_supported (A.support i) (A.corrected_mem i x))
  · have he : A.project x = A.residual x :=
      congrArg Subtype.val (keep_self _ _ ⟨_,A.residual_supported x hx hz⟩)
    rw [he]
    exact (sub_sub_cancel x (D.d₂.linear (A.filling x))).symm

private theorem piece_bound {ι J : Type} {w : ι → ℝ} (U : J → Set ι) (i : J)
    {x : space w} {t : ℝ} (hx : coordinates w x ∈ filtration w t) :
    coordinates w (piece w U i x) ∈ filtration w t :=
  keep_weight w {k | owner U k = some i} x hx

theorem corrected_bound (x : space D.w₁) (t : ℝ)
    (hx : coordinates D.w₁ x ∈ filtration D.w₁ t) (i : A.J) :
    coordinates D.w₁ (A.corrected i x) ∈ filtration D.w₁ (t + A.s) := by
  have hi (j : A.J) : coordinates D.w₁ (edgePart A.W j x) ∈ filtration D.w₁ t :=
    piece_bound (fun k => (A.W k).S₁) j hx
  have hd (j : A.J) : coordinates D.w₀ (D.d₁.linear (edgePart A.W j x)) ∈ filtration D.w₀ t := by
    rw [D.d₁.coordinates_linear]
    simpa only [add_zero] using D.d₁.shift _ _ (hi j)
  have h (j k : A.J) : coordinates D.w₁ (A.connector j k x) ∈ filtration D.w₁ (t + A.s) := by
    change coordinates D.w₁ ((A.paths j k).linear _) ∈ _
    rw [Operator.coordinates_linear]
    exact (A.paths j k).shift _ _ (piece_bound (fun z => (A.W z).S₀) k (hd j))
  rw [corrected_eval,map_add,map_sub,map_sum,map_sum]
  let S := filtration D.w₁ (t + A.s)
  exact S.add_mem (S.sub_mem ((energy _).antitone (add_le_of_nonpos_right A.nonpos) (hi i))
    (S.sum_mem (fun j _ => h i j))) (S.sum_mem (fun j _ => h j i))

theorem project_bound :
    ∃ s : ℝ, ∀ x t, coordinates D.w₁ x ∈ filtration D.w₁ t →
      coordinates D.w₁ (A.project x) ∈ filtration D.w₁ (t + s) := by
  refine ⟨A.s + A.s,fun x t hx => ?_⟩
  have hf : coordinates D.w₂ (A.filling x) ∈ filtration D.w₂ (t + (A.s + A.s)) := by
    rw [filling,LinearMap.sum_apply,map_sum,← add_assoc]
    apply AddSubgroup.sum_mem
    intro i _
    rw [LinearMap.comp_apply,Operator.coordinates_linear]
    exact (A.H i).shift _ _ (A.corrected_bound x t hx i)
  apply keep_weight _ _ (A.residual x)
  change coordinates D.w₁ (x - D.d₂.linear (A.filling x)) ∈ _
  rw [map_sub,Operator.coordinates_linear]
  exact (filtration _ _).sub_mem
    ((energy _).antitone (add_le_of_nonpos_right (add_nonpos A.nonpos A.nonpos)) hx)
    (by simpa only [add_zero] using D.d₂.shift _ _ hf)

end ConeCover
end
end WildKnot.Chains.Cells.Part
