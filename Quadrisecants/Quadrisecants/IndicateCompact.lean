import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Finiteness

/-! A finite system of loop generators and nullhomotopies in a subspace
is already realized in a compact subset, with the same base point. -/
namespace Quadrisecants.Indicate
open Set FundamentalGroup
noncomputable section

variable {X : Type*} [TopologicalSpace X] {K V U : Set X} {x : X}

abbrev atPt (h : x ∈ K) : K := ⟨x,h⟩

abbrev inc (s : K ⊆ U) (h : x ∈ K) :
    FundamentalGroup K (atPt h) →* FundamentalGroup U (atPt (s h)) :=
  FundamentalGroup.map (ContinuousMap.inclusion s) (atPt h)

theorem inc_comp (a : K ⊆ V) (b : V ⊆ U) (h : x ∈ K) :
    (inc b (a h)).comp (inc a h) = inc (a.trans b) h := by
  apply MonoidHom.ext
  rintro ⟨p⟩
  induction p using Path.Homotopic.Quotient.ind
  rfl

theorem compact_loop (o : U) (g : FundamentalGroup U o) :
    ∃ (K : Set X) (_ : IsCompact K) (s : K ⊆ U) (h : o.val ∈ K),
      ∃ z, inc s h z = g := by
  rcases g with ⟨g⟩
  induction g using Path.Homotopic.Quotient.ind with
  | mk p =>
    let K := range (fun t => (p t).val)
    have h : o.val ∈ K := ⟨0,congrArg Subtype.val p.source⟩
    let q : Path (atPt h) (atPt h) := {
      toFun := fun t => ⟨(p t).val,mem_range_self t⟩
      continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
      source' := Subtype.ext (congrArg (Subtype.val : U → X) p.source)
      target' := Subtype.ext (congrArg (Subtype.val : U → X) p.target) }
    exact ⟨K,isCompact_range (continuous_subtype_val.comp p.continuous),
      range_subset_iff.mpr (fun t => (p t).property),h,fromPath (.mk q),rfl⟩

theorem compact_eq (s : K ⊆ U) (h : x ∈ K) (a b : FundamentalGroup K (atPt h))
    (eq : inc s h a = inc s h b) :
    ∃ D : Set X, IsCompact D ∧ D ⊆ U ∧
      ∀ {V : Set X} (kv : K ⊆ V), D ⊆ V → inc kv h a = inc kv h b := by
  rcases a with ⟨a⟩
  rcases b with ⟨b⟩
  induction a using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction b using Path.Homotopic.Quotient.ind with
    | mk q =>
      let i := ContinuousMap.inclusion s
      have he : Path.Homotopic.Quotient.mk (p.map i.continuous) =
          Path.Homotopic.Quotient.mk (q.map i.continuous) := congrArg FundamentalGroup.toPath eq
      obtain ⟨H⟩ := Path.Homotopic.Quotient.exact he
      refine ⟨range (fun t => (H t).val),isCompact_range (continuous_subtype_val.comp H.continuous),
        range_subset_iff.mpr (fun t => (H t).property),?_⟩
      intro V kv dv
      let j := ContinuousMap.inclusion kv
      let H' : (p.map j.continuous).Homotopy (q.map j.continuous) := {
        toFun := fun t => ⟨(H t).val,dv (mem_range_self t)⟩
        continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
        map_zero_left := fun t => Subtype.ext (congrArg (Subtype.val : U → X) (H.apply_zero t))
        map_one_left := fun t => Subtype.ext (congrArg (Subtype.val : U → X) (H.apply_one t))
        prop' := fun t u hu => Subtype.ext (congrArg (Subtype.val : U → X) (H.prop t u hu)) }
      exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.mpr ⟨H'⟩)

theorem compact_generators {ι : Type*} [Finite ι] (o : U)
    (p : FreeGroup ι →* FundamentalGroup U o) :
    ∃ (K : Set X) (_ : IsCompact K) (s : K ⊆ U) (h : o.val ∈ K),
      ∃ q : FreeGroup ι →* FundamentalGroup K (atPt h), (inc s h).comp q = p := by
  choose D cd du hd z hz using fun i : ι => compact_loop o (p (FreeGroup.of i))
  let K := {o.val} ∪ ⋃ i, D i
  have s : K ⊆ U := union_subset (singleton_subset_iff.mpr o.2) (iUnion_subset du)
  have h : o.val ∈ K := Or.inl rfl
  have t (i : ι) : D i ⊆ K := (subset_iUnion D i).trans subset_union_right
  refine ⟨K,isCompact_singleton.union (isCompact_iUnion cd),s,h,
    FreeGroup.lift (fun i => inc (t i) (hd i) (z i)),?_⟩
  apply FreeGroup.ext_hom
  intro i
  rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of]
  exact (DFunLike.congr_fun (inc_comp (t i) s (hd i)) (z i)).trans (hz i)

end
end Quadrisecants.Indicate
