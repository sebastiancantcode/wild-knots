import Quadrisecants.EndCollarBottom
import Quadrisecants.EndCollarExterior
import Quadrisecants.EndCollarDiameterPlane

/-!
# The surviving boundary planes come from the chart balls

Inside the union of the punctured rims each rim is relatively open.
The coordinate charts on the rims therefore furnish disjoint open
plane charts on the surviving compactification boundary.
-/

namespace Quadrisecants.EndCollar.CutBall
open Set Topology
noncomputable section

variable {Y : Type*} [MetricSpace Y] {ι : Type} [Finite ι]
    {K J : Set Y} {B : ι → CutBall K}

def rims (B : ι → CutBall K) (J : Set Y) := (⋃ i, (B i).rim) \ J

omit [Finite ι] in
theorem rims_sub (sep : Pairwise (fun i j => Disjoint (B i).solid (B j).solid)) :
    rims B J ⊆ exterior B \ J := by
  rintro y ⟨h,hj⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  refine ⟨mem_exterior.mpr fun j h' => ?_,hj⟩
  by_cases e : i = j
  · exact ((B i).rim_eq.subset hi).2 (e.symm ▸ h')
  exact disjoint_left.mp (sep e) ((B i).rim_subset hi) ((B j).hole_subset h')

theorem open_rim (sep : Pairwise (fun i j => Disjoint (B i).solid (B j).solid))
    (i : ι) : IsOpen {z : rims B J | z.val ∈ (B i).rim} := by
  have eq : {z : rims B J | z.val ∈ (B i).rim} =
      ⋂ j ∈ ({i}ᶜ : Set ι), (Subtype.val : rims B J → Y) ⁻¹' (B j).solidᶜ := by
    ext z
    rw [mem_iInter₂]
    constructor
    · intro h j neq
      exact disjoint_left.mp (sep (Ne.symm neq)) ((B i).rim_subset h)
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp z.property.1
      by_cases e : j = i
      · exact e ▸ hj
      exact (h j e ((B j).rim_subset hj)).elim
  rw [eq]
  exact (Set.toFinite _).isOpen_biInter fun j _ =>
    (B j).compact.isClosed.isOpen_compl.preimage continuous_subtype_val

theorem model_of_rims (two : ∃ i j : ι, ∀ k : ι, k = i ∨ k = j)
    (sep : Pairwise (fun i j => Disjoint (B i).solid (B j).solid))
    (att : ∀ i, ∃ x ∈ (B i).rim, (B i).solid ∩ J = {x})
    (model : MissingBoundary (exterior B \ J) (rims B J)) :
    SphericalEnd (exterior B \ J) := by
  choose x pole contact using att
  let R := rims B J
  let D (i : ι) := {z : R | z.val ∈ (B i).rim}
  have eq (i : ι) : (Subtype.val : R → Y) '' D i = (B i).rim \ {x i} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,fun he => z.property.2 ((contact i).symm.subset he).2⟩
    · rintro ⟨hy,miss⟩
      have out : y ∉ J := fun h => miss ((contact i).subset ⟨(B i).rim_subset hy,h⟩)
      exact ⟨⟨y,mem_iUnion.mpr ⟨i,hy⟩,out⟩,hy,rfl⟩
  let a (i : ι) := ((IsEmbedding.subtypeVal.homeomorphImage (D i)).trans
    (Homeomorph.setCongr (eq i))).trans ((B i).puncture (x i) (pole i)).some
  let d (i : ι) (t : ℂ) : R := ((a i).symm t).val
  apply model.to_model (rims_sub sep) two d
  · exact fun i => (open_rim sep i).isOpenEmbedding_subtypeVal.comp (a i).symm.isOpenEmbedding
  · intro i j ij
    apply disjoint_left.mpr
    rintro z ⟨s,rfl⟩ hj
    have hi : d i s ∈ D i := ((a i).symm s).property
    have h : d i s ∈ D j := by
      obtain ⟨u,hu⟩ := hj
      exact hu ▸ (show d j u ∈ D j from ((a j).symm u).property)
    exact disjoint_left.mp (sep ij) ((B i).rim_subset hi) ((B j).rim_subset h)
  · intro z
    obtain ⟨i,hi⟩ := mem_iUnion.mp z.property.1
    let y : D i := ⟨z,hi⟩
    exact ⟨i,a i y,congrArg Subtype.val ((a i).symm_apply_apply y)⟩

end
end Quadrisecants.EndCollar.CutBall
