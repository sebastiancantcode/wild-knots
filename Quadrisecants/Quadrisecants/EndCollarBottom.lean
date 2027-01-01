import Quadrisecants.EndCollarTucker

/-!
# Reading off the surviving boundary of a compactification

A boundary-preserving homeomorphism induces an embedding of the
surviving part of the collar bottom into the original spatial model.
If its range is a disjoint union of one or two relatively open planes,
these give the charts needed by the small-loop argument.
-/

namespace Quadrisecants.EndCollar
open Set Topology unitInterval
open scoped ContinuousMap
noncomputable section

variable {Y : Type*} [MetricSpace Y] {M R : Set Y}

/-- A compactification with a collared boundary sphere. The surviving
boundary is carried precisely to R in the original spatial model. -/
def MissingBoundary (M R : Set Y) : Prop :=
  ∃ (N : Type) (_ : TopologicalSpace N) (_ : CompactSpace N) (_ : T2Space N)
    (Λ : Set N) (c : C(BoundarySphere × I,N)) (e : ↥Λᶜ ≃ₜ ↥M),
    IsClosed Λ ∧ Function.Injective c ∧ Λ ⊆ interior (range c) ∧
    (∀ q : BoundarySphere × I, 0 < q.2 → c q ∉ Λ) ∧
    (∀ y : ↥Λᶜ, (e y).val ∈ R ↔ ∃ z : BoundarySphere, c (z,0) = y.val)

theorem MissingBoundary.to_model (h : MissingBoundary M R)
    (sub : R ⊆ M) {ι : Type} [Finite ι]
    (two : ∃ i j : ι, ∀ k : ι, k = i ∨ k = j)
    (d : ι → ℂ → ↥R) (op : ∀ i, IsOpenEmbedding (d i))
    (sep : Pairwise (fun i j => Disjoint (range (d i)) (range (d j))))
    (cover : ∀ z : R, ∃ i, z ∈ range (d i)) : SphericalEnd M := by
  obtain ⟨N,topo,compact,t2,Λ,c,e,cl,inj,near,free,bound⟩ := h
  let A := {z : BoundarySphere | c (z,0) ∉ Λ}
  let f : ↥A → ↥Λᶜ := fun z => ⟨c (z,0),z.property⟩
  have cemb := c.continuous.isClosedEmbedding inj
  have emb : IsEmbedding f := by
    apply (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp
    exact cemb.isEmbedding.comp ((isEmbedding_prodMkLeft (0:I)).comp IsEmbedding.subtypeVal)
  let g : ↥A → Y := fun z => (e (f z)).val
  have em : IsEmbedding g := IsEmbedding.subtypeVal.comp (e.isEmbedding.comp emb)
  have rg : range g = R := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact (bound (f z)).mpr ⟨z,rfl⟩
    · intro hx
      obtain ⟨y,hy⟩ := e.surjective ⟨x,sub hx⟩
      obtain ⟨z,hz⟩ := (bound y).mp (by rw [hy]; exact hx)
      have off : z ∈ A := fun h => y.property (hz ▸ h)
      exact ⟨⟨z,off⟩,congrArg Subtype.val ((congrArg e
        (show f ⟨z,off⟩ = y from Subtype.ext hz)).trans hy)⟩
  let a := em.toHomeomorph.trans (Homeomorph.setCongr rg)
  have oa : IsOpen A :=
    cl.isOpen_compl.preimage (c.continuous.comp (continuous_id.prodMk continuous_const))
  let k : R → BoundarySphere := fun z => (a.symm z).val
  have ok : IsOpenEmbedding k := oa.isOpenEmbedding_subtypeVal.comp a.symm.isOpenEmbedding
  let _ := Fintype.ofFinite ι
  let v := Fintype.equivFin ι
  let D (i : Fin (Fintype.card ι)) : ℂ → BoundarySphere := k ∘ d (v.symm i)
  refine ⟨N,topo,compact,t2,Λ,c,Fintype.card ι,D,⟨e⟩,inj,near,free,fun i => ok.comp (op _),?_,?_,?_⟩
  · intro i j ij
    apply disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨w,hw⟩
    exact disjoint_left.mp (sep (v.symm.injective.ne ij))
      (mem_range_self u) ⟨w,ok.injective hw⟩
  · obtain ⟨i,j,all⟩ := two
    have low : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    have high : Fintype.card ι ≤ 2 := by
      classical
      have incl : (Finset.univ : Finset ι) ⊆ {i,j} := by
        intro p _
        simpa only [Finset.mem_insert,Finset.mem_singleton] using all p
      simpa using (Finset.card_le_card incl).trans (Finset.card_insert_le i {j})
    omega
  · intro z
    constructor
    · intro hz
      obtain ⟨i,t,ht⟩ := cover (a ⟨z,hz⟩)
      refine mem_iUnion.mpr ⟨v i,t,?_⟩
      change k (d (v.symm (v i)) t) = z
      rw [v.symm_apply_apply,ht]
      exact congrArg Subtype.val (a.symm_apply_apply _)
    · intro hz
      obtain ⟨i,t,rfl⟩ := mem_iUnion.mp hz
      exact (a.symm (d (v.symm i) t)).property

end
end Quadrisecants.EndCollar
