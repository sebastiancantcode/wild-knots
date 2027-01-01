import Quadrisecants.EndCollarDisks

/-!
# Retracting punctured plane charts onto the complement of open disks

In each chart replace the radius by its maximum with a fixed positive
number. Outside the union of the corresponding closed disks this is
the identity. The map is continuous on the complement of the centers.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Trace
noncomputable section

private def radial (r : ℝ) (x : ℂ) := max 1 (r / ‖x‖) • x

private theorem radial_outside {r : ℝ} {x : ℂ} (hx : x ≠ 0) :
    radial r x ∉ ball 0 r := by
  rw [mem_ball,dist_zero_right,radial,norm_smul_of_nonneg
    (zero_le_one.trans (le_max_left _ _))]
  exact not_lt.mpr ((div_le_iff₀ (norm_pos_iff.mpr hx)).mp (le_max_right _ _))

private theorem radial_fixed {r : ℝ} {x : ℂ} (hx : x ∉ ball 0 r) : radial r x = x := by
  by_cases h : x = 0
  · simp [radial,h]
  rw [mem_ball,dist_zero_right,not_lt] at hx
  rw [radial,max_eq_left ((div_le_one (norm_pos_iff.mpr h)).mpr hx),one_smul]

variable {S ι : Type*} [TopologicalSpace S] {d : ι → ℂ → S}

def centers (d : ι → ℂ → S) := range (fun i => d i 0)

private theorem move_exists (op : ∀ i, IsOpenEmbedding (d i))
    (sep : Pairwise (fun i j => Disjoint (range (d i)) (range (d j))))
    (r : ℝ) (x : S) :
    ∃ y : S, (∀ i t, d i t = x → y = d i (radial r t)) ∧
      (x ∉ disks d r → y = x) := by
  by_cases h : ∃ i t, d i t = x
  · obtain ⟨i,t,rfl⟩ := h
    refine ⟨d i (radial r t),?_,?_⟩
    · intro j u hu
      by_cases eq : i = j
      · subst j
        rw [(op i).injective hu]
      exact (disjoint_left.mp (sep eq) (mem_range_self t) ⟨u,hu⟩).elim
    · intro hd
      rw [radial_fixed (show t ∉ ball 0 r from fun ht =>
        hd (mem_iUnion.mpr ⟨i,t,ht,rfl⟩))]
  exact ⟨x,fun i t ht => (h ⟨i,t,ht⟩).elim,fun _ => rfl⟩

variable [Finite ι] [T2Space S]

private theorem move_continuous (op : ∀ i, IsOpenEmbedding (d i))
    {r : ℝ} (f : S → S) (rule : ∀ i t, f (d i t) = d i (radial r t))
    (fixed : ∀ x ∉ disks d r, f x = x) :
    Continuous (fun x : ↥(centers d)ᶜ => f x.val) := by
  let Y := (centers d)ᶜ
  let A (i : ι) := (Subtype.val : Y → S) ⁻¹' range (d i)
  let B := (Subtype.val : Y → S) ⁻¹' (closure (disks d r))ᶜ
  have charts (i : ι) : ContinuousOn (fun x : Y => f x.val) (A i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    choose q hq using fun x : A i => (show x.val.val ∈ range (d i) from x.property)
    have cq : Continuous q := (op i).isEmbedding.continuous_iff.mpr
      (show Continuous (d i ∘ q) by
        rw [show d i ∘ q = fun x => x.val.val from funext hq]
        exact continuous_subtype_val.comp continuous_subtype_val)
    have ne (x : A i) : ‖q x‖ ≠ 0 := by
      intro h
      exact x.val.property ⟨i,(congrArg (d i) (norm_eq_zero.mp h).symm).trans (hq x)⟩
    have cr : Continuous (fun x => radial r (q x)) :=
      (continuous_const.max (continuous_const.div cq.norm ne)).smul cq
    exact ((op i).continuous.comp cr).congr fun x =>
      (rule i (q x)).symm.trans (congrArg f (hq x))
  have region := ContinuousOn.iUnion_of_isOpen charts (fun i =>
    (op i).isOpen_range.preimage continuous_subtype_val)
  have outer : ContinuousOn (fun x : Y => f x.val) B :=
    continuous_subtype_val.continuousOn.congr fun x hx =>
      fixed x.val (fun h => hx (subset_closure h))
  have cover : (⋃ i, A i) ∪ B = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x.val ∈ closure (disks d r)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_disks op r h)
      exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    exact Or.inr h
  apply continuousOn_univ.mp
  rw [← cover]
  exact region.union_of_isOpen outer
    (isOpen_iUnion fun i => (op i).isOpen_range.preimage continuous_subtype_val)
    (isClosed_closure.isOpen_compl.preimage continuous_subtype_val)

/-- The punctured surface retracts onto the closed cross-section. -/
theorem retract_disks (op : ∀ i, IsOpenEmbedding (d i))
    (sep : Pairwise (fun i j => Disjoint (range (d i)) (range (d j))))
    {r : ℝ} (hr : 0 < r) :
    ∃ sub : (disks d r)ᶜ ⊆ (centers d)ᶜ,
      ∃ g : C(↥(centers d)ᶜ,↥(disks d r)ᶜ),
        g.comp (ContinuousMap.inclusion sub) = ContinuousMap.id _ := by
  choose f eq fixed using move_exists op sep r
  have rule (i : ι) (t : ℂ) := eq (d i t) i t rfl
  have sub : (disks d r)ᶜ ⊆ (centers d)ᶜ := by
    rintro _ hx ⟨i,rfl⟩
    exact hx (mem_iUnion.mpr ⟨i,0,mem_ball_self hr,rfl⟩)
  have lands (x : ↥(centers d)ᶜ) : f x.val ∈ (disks d r)ᶜ := by
    intro h
    by_cases hx : x.val ∈ disks d r
    · obtain ⟨i,t,_,ht⟩ := mem_iUnion.mp hx
      have ne : t ≠ 0 := fun e => x.property ⟨i,e ▸ ht⟩
      have hf : f x.val = d i (radial r t) := eq _ _ _ ht
      obtain ⟨j,u,hu,he⟩ := mem_iUnion.mp h
      by_cases ij : i = j
      · subst j
        have e := (op i).injective (he.trans hf)
        exact radial_outside ne (e ▸ hu)
      exact disjoint_left.mp (sep ij) ⟨_,hf.symm⟩ ⟨_,he⟩
    exact hx (fixed _ hx ▸ h)
  exact ⟨sub,⟨fun x => ⟨f x.val,lands x⟩,(move_continuous op f rule fixed).subtype_mk _⟩,
    ContinuousMap.ext fun x => Subtype.ext (fixed _ x.property)⟩

end
end Quadrisecants.EndCollar
