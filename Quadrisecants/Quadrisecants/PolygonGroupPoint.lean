import Quadrisecants.PolygonGroupCone
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Join
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Module

/-!
# A cone avoiding one point

The cone vertex can be chosen outside the finitely many planes through
the deleted point and the occupied edges of the cycle.
-/

namespace Quadrisecants.PolygonGroup
open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem cone_avoids_point {x y p v : E} (edge : segment ℝ x y ⊆ {p}ᶜ)
    (ne : v ∉ Submodule.span ℝ {x - p, y - p}) :
    convexHull ℝ {p + v, x, y} ⊆ {p}ᶜ := by
  let S := Submodule.span ℝ {x - p, y - p}
  rw [← convexJoin_singleton_segment, convexJoin_singleton_left]
  rintro z hz heq
  change z = p at heq
  subst z
  obtain ⟨w,hw,a,b,_,_,hab,eq⟩ := mem_iUnion₂.mp hz
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_add] at hab
    rw [h, hab, zero_smul, one_smul, zero_add] at eq
    exact edge hw eq
  have hwS : w - p ∈ S := by
    obtain ⟨c,d,_,_,hcd,rfl⟩ := hw
    have he : c • x + d • y - p = c • (x - p) + d • (y - p) := by
      calc
        _ = c • x + d • y - (c + d) • p := by rw [hcd, one_smul]
        _ = _ := by module
    rw [he]
    exact S.add_mem (S.smul_mem _ (Submodule.subset_span (by simp)))
      (S.smul_mem _ (Submodule.subset_span (by simp)))
  have hv : a • v = (-b) • (w - p) := by
    calc
      _ = (a • (p + v) + b • w) - (a + b) • p - b • (w - p) := by module
      _ = _ := by rw [eq, hab, one_smul, sub_self, zero_sub, neg_smul]
  apply ne
  rw [← inv_smul_smul₀ ha v, hv]
  exact S.smul_mem _ (S.smul_mem _ hwS)

theorem point_zero (hd : Module.finrank ℝ E = 3) (p : E) :
    Subsingleton ((model E).groups.H ({p}ᶜ)) := by
  apply zero_of_cones
  intro c
  let S (e : E × E) := Submodule.span ℝ {e.1 - p, e.2 - p}
  have small (e : E × E) : S e < ⊤ := by
    apply span_lt_top_of_ncard_lt_finrank ((finite_singleton _).insert _)
    apply lt_of_le_of_lt (ncard_insert_le _ _)
    rw [ncard_singleton, hd]
    decide
  have dense (s : Finset (E × E)) : Dense {v : E | ∀ e ∈ s, v ∉ S e} := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s _ ih =>
      have h : Dense ((S e : Set E)ᶜ) := by
        apply interior_eq_empty_iff_dense_compl.mp
        exact Set.not_nonempty_iff_eq_empty.mp
          (fun hs => (small e).ne ((S e).eq_top_of_nonempty_interior' hs))
      have : FiniteDimensional ℝ E := .of_finrank_eq_succ hd
      apply (h.inter_of_isOpen_left ih (S e).isClosed_of_finiteDimensional.isOpen_compl).mono
      rintro v ⟨hv,hs⟩ f hf
      rcases Finset.mem_insert.mp hf with rfl | hmem
      · exact hv
      · exact hs f hmem
  obtain ⟨v,hv⟩ := (dense c.val.support).nonempty
  exact ⟨p + v, fun e he => cone_avoids_point (c.property.1 e he)
    (hv e (Finsupp.mem_support_iff.mpr he))⟩

end
end Quadrisecants.PolygonGroup
