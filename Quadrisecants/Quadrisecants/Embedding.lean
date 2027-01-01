import Quadrisecants.Exact
import Mathlib.Topology.Separation.Hausdorff

/-!
# The polynomial curve embeds the source circle

This uses only the coordinate formula and compactness of the unit circle.
It makes no assumption about the knot type.
-/

namespace Quadrisecants.LineModel
open Quadrisecants.Witness
open Quadrisecants.Horizontal (radiusSq radius_formula antipodes)

noncomputable section

def source : Set Param := {p | unit p}

theorem injective_on_circle : Set.InjOn curve source := by
  intro a ha b hb e
  by_contra h
  have hx : X a.1 = X b.1 := congrArg Prod.fst e
  have hy : Y a.1 a.2 = Y b.1 b.2 := congrArg (fun p : Space => p.2.1) e
  have hz : Z a.1 a.2 = Z b.1 b.2 := congrArg (fun p : Space => p.2.2) e
  have hr : radiusSq a = radiusSq b := by unfold radiusSq; rw [hx,hy]
  have hA : radiusSq a = (1+2*a.1^2)^2 := radius_formula ha
  have hB : radiusSq b = (1+2*b.1^2)^2 := radius_formula hb
  rw [hA,hB] at hr
  have he := (sq_eq_sq₀ (by positivity : 0 ≤ 1+2*a.1^2)
    (by positivity : 0 ≤ 1+2*b.1^2)).mp hr
  have negb := antipodes ha hb h hz (by linarith)
  have xa : X a.1 = 0 := by
    have hh : X b.1 = -X a.1 := by rw [negb]; simp only [X]; ring
    linarith
  have ya : Y a.1 a.2 = 0 := by
    have hh : Y b.1 b.2 = -Y a.1 a.2 := by rw [negb]; simp only [Y]; ring
    linarith
  unfold radiusSq at hA
  rw [xa,ya] at hA
  have hpos : 0 < (1+2*a.1^2)^2 := by positivity
  linarith

theorem compact_circle : IsCompact source := by
  have h : IsClosed source := isClosed_eq
    (show Continuous (fun p : Param => p.1^2 + p.2^2) by fun_prop)
    (continuous_const (y := (1:ℝ)))
  apply (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (-1:ℝ) 1 ×ˢ Set.Icc (-1:ℝ) 1)).of_isClosed_subset h
  intro p hp
  change p.1^2 + p.2^2 = 1 at hp
  change (-1 ≤ p.1 ∧ p.1 ≤ 1) ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1)
  constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem closed_embedding :
    Topology.IsClosedEmbedding (fun p : source => curve p.val) := by
  let _ : CompactSpace source := isCompact_iff_compactSpace.mp compact_circle
  have h : Continuous (fun p : source => curve p.val) := by
    unfold curve x y z X Y Z
    fun_prop
  exact h.isClosedEmbedding (fun a b he => Subtype.ext (injective_on_circle a.2 b.2 he))

end
end Quadrisecants.LineModel

