module

public import WildKnot.AngularAxis
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Normed.Module.Ball.Exterior
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

/-!
# Cutting off a circle-valued function near infinity

Outside a large closed ball the map lifts to the line, since the exterior
is simply connected. Extend the lift from a slightly smaller exterior by
Tietze, and subtract it with a cutoff. The correction is globally real
valued, and can be chosen to vanish on any given bounded set.
-/

namespace WildKnot.Cutoff
open Set Topology Metric
noncomputable section

variable {N E : Type} [TopologicalSpace N] [CompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The lift on the exterior extends to a real map on the whole space,
with no bound on its size at infinity. -/
private theorem lift_exterior (hd : 3 ≤ Module.finrank ℝ E)
    {R : ℝ} {A : Set E} (hA : A ⊆ closedBall 0 R) (m : C(↥(Aᶜ),Angle)) :
    ∃ L : C(E,ℝ), ∀ x : ↥(Aᶜ), R+1 ≤ dist x.val 0 → (L x.val : Angle) = m x := by
  let U := (closedBall (0 : E) R)ᶜ
  have hU : U ⊆ Aᶜ := compl_subset_compl.mpr hA
  have h : 2 < Module.rank ℝ E := by
    exact_mod_cast Module.lt_rank_of_lt_finrank (show 2 < Module.finrank ℝ E from hd)
  let : SimplyConnectedSpace ↥U := TauCeti.simplyConnectedSpace_compl_closedBall h 0 R
  let : LocallyPathConnectedSpace ↥U :=
    IsOpen.locallyPathConnectedSpace (isClosed_closedBall.isOpen_compl)
  let f := m.comp (ContinuousMap.inclusion hU)
  obtain ⟨a⟩ := (inferInstance : Nonempty ↥U)
  obtain ⟨g,⟨_,hg⟩,_⟩ := (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts
    f a _ (AngularAxis.representative_coe (f a))
  let V := (ball (0 : E) (R+1))ᶜ
  have hV : V ⊆ U := compl_subset_compl.mpr (closedBall_subset_ball (lt_add_one _))
  obtain ⟨L,hL⟩ := (g.comp (ContinuousMap.inclusion hV)).exists_restrict_eq
    (isOpen_ball.isClosed_compl)
  refine ⟨L,fun x hx => ?_⟩
  have hv : x.val ∈ V := fun h => hx.not_gt (mem_ball.mp h)
  have he : L x.val = g ⟨x.val,hV hv⟩ := DFunLike.congr_fun hL ⟨x.val,hv⟩
  rw [he]
  exact congrFun hg ⟨x.val,hV hv⟩

/-- Change a circle-valued function by a real gauge to be zero off a
compact set, preserving its prescribed values on a bounded subset. -/
theorem cutoff (hd : 3 ≤ Module.finrank ℝ E) (K : C(N,E)) (m : C(↥((range K)ᶜ),Angle))
    {S : Set E} (hs : Bornology.IsBounded S) :
    ∃ (m' : C(↥((range K)ᶜ),Angle)) (g : C(↥((range K)ᶜ),ℝ)) (T : Set E),
      IsCompact T ∧ (∀ x, m' x = m x + (g x : Angle)) ∧
      (∀ x, x.val ∈ S → m' x = m x) ∧ (∀ x, x.val ∉ T → m' x = 0) := by
  obtain ⟨R,hR⟩ := (hs.union (isCompact_range K.continuous).isBounded).subset_closedBall 0
  obtain ⟨h₁,h₂⟩ := union_subset_iff.mp hR
  obtain ⟨L,hL⟩ := lift_exterior hd h₂ m
  let g : C(↥((range K)ᶜ),ℝ) := ⟨fun x => -(min 1 (max 0 (dist x.val 0 - R)) * L x.val),
    by fun_prop⟩
  let m' : C(↥((range K)ᶜ),Angle) :=
    ⟨fun x => m x + (g x : Angle),
      m.continuous.add ((AddCircle.continuous_mk' (1 : ℝ)).comp g.continuous)⟩
  refine ⟨m',g,closedBall 0 (R+1),isCompact_closedBall _ _,fun _ => rfl,?_,?_⟩
  · intro x hx
    have hz : dist x.val 0 - R ≤ 0 := sub_nonpos.mpr (mem_closedBall.mp (h₁ hx))
    have he : g x = 0 := by simp [g,max_eq_left hz,-dist_zero_right]
    change m x + (g x : Angle) = m x
    rw [he,AddCircle.coe_zero,add_zero]
  · intro x hx
    have hz := (lt_of_not_ge (fun h => hx (mem_closedBall.mpr h))).le
    have h1 : 1 ≤ max 0 (dist x.val 0 - R) := le_max_of_le_right (by linarith)
    have he : g x = -L x.val := by simp [g,min_eq_left h1,-dist_zero_right]
    change m x + (g x : Angle) = 0
    rw [he,AddCircle.coe_neg,hL x hz,add_neg_cancel]

/-- The ambient space used for the initial Berry phase. -/
theorem space (K : C(N,ℂ × ℝ)) (m : C(↥((range K)ᶜ),Angle))
    {S : Set (ℂ × ℝ)} (hs : Bornology.IsBounded S) :
    ∃ (m' : C(↥((range K)ᶜ),Angle)) (g : C(↥((range K)ᶜ),ℝ)) (T : Set (ℂ × ℝ)),
      IsCompact T ∧ (∀ x, m' x = m x + (g x : Angle)) ∧
      (∀ x, x.val ∈ S → m' x = m x) ∧ (∀ x, x.val ∉ T → m' x = 0) :=
  cutoff (by rw [Module.finrank_prod,Complex.finrank_real_complex,Module.finrank_self]) K m hs

end
end WildKnot.Cutoff
