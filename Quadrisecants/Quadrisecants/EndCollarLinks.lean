import Quadrisecants.EndCollarFaces
import Quadrisecants.EndCollarInterior

/-!
# Local finite triangulations of the complement

A face chart may be empty after deletion. At points of the surviving
space its upper stars give open path-connected neighborhoods. These
two observations suffice for the refinement and local connectivity
requirements in the compactness argument.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Filter
noncomputable section

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]

theorem finite_components_of_equiv (e : X ≃ₜ Z) [Finite (ZerothHomotopy Z)] :
    Finite (ZerothHomotopy X) := by
  let f : ZerothHomotopy Z → ZerothHomotopy X :=
    Quotient.map e.symm fun _ _ h => Joined.map h e.symm.continuous
  apply Finite.of_surjective f
  intro c
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective c
  exact ⟨ZerothHomotopy.mk (e x),congrArg ZerothHomotopy.mk (e.symm_apply_apply x)⟩

theorem fg_of_equiv (e : X ≃ₜ Z) (fg : ∀ z : Z, Group.FG (FundamentalGroup Z z)) :
    ∀ x : X, Group.FG (FundamentalGroup X x) := by
  intro x
  let iso := (VanKampen.induced e.toHomotopyEquiv x).symm
  exact Group.fg_of_surjective (hG := fg (e x)) (f := iso.toMonoidHom) iso.surjective

variable {Y : Type*} [MetricSpace Y] {T : Set Y} {y : Y}

/-- Local stars after subdivision, with a subcomplex removed. -/
def FaceCharts (T : Set Y) (y : Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ ball y δ ∧
    ∃ (n : ℕ) (F : Set (Set (Fin n))), Link.Filled F ∧
      Nonempty (↥(T ∩ V) ≃ₜ ↥(Link.region F))

theorem FaceCharts.charts (h : FaceCharts T y) : ChartsAt T y := by
  intro δ hδ
  obtain ⟨V,op,mem,sub,n,F,fill,⟨f⟩⟩ := h δ hδ
  let S := (Subtype.val : T → Y) ⁻¹' V
  let e := (IsEmbedding.subtypeVal.homeomorphImage S).trans
    ((Homeomorph.setCongr (Subtype.image_preimage_coe T V)).trans f)
  obtain ⟨fin,fg⟩ := Link.finite fill
  exact ⟨V,op,mem,sub,small_of_fg (fg_of_equiv e fg),finite_components_of_equiv e⟩

theorem locally_of_faces (h : ∀ y ∈ T, FaceCharts T y) : LocallyPathConnectedSpace ↥T := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro x U opU hx
  obtain ⟨δ,hδ,s⟩ := Metric.isOpen_iff.mp opU x hx
  obtain ⟨V,op,mem,sub,n,F,_,⟨f⟩⟩ := h x x.property δ hδ
  let S := (Subtype.val : T → Y) ⁻¹' V
  have opS : IsOpen S := op.preimage continuous_subtype_val
  let e := (IsEmbedding.subtypeVal.homeomorphImage S).trans
    ((Homeomorph.setCongr (Subtype.image_preimage_coe T V)).trans f)
  let p : S := ⟨x,mem⟩
  let W := Link.star F (Link.live (e p).val)
  have pc : IsPathConnected W := (Link.connected_star
    (Link.nonempty_live (e p)) (e p).property.2.2).isPathConnected
  have opW : IsOpen W := Link.open_star
  have w : e p ∈ W := Subset.rfl
  have ne := opS.isOpenEmbedding_subtypeVal.image_mem_nhds.mpr
    ((opW.preimage e.continuous).mem_nhds (show p ∈ e ⁻¹' W from w))
  apply Filter.mem_of_superset ne
  rintro _ ⟨z,hz,rfl⟩
  have path := (pc.joinedIn _ w _ hz).map e.symm.continuous.continuousOn
  rw [e.symm_apply_apply,e.symm_apply_apply] at path
  apply (path.map continuous_subtype_val.continuousOn).mono
  rintro _ ⟨q,_,rfl⟩
  exact s (sub q.property)

end
end Quadrisecants.EndCollar
