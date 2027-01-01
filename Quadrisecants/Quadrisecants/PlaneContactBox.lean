import Quadrisecants.LocalBox
import Quadrisecants.PlaneContactFaces
import Quadrisecants.PlaneContactSequence

/-! The box boundary meets the deleted arc in a nonempty compact set.
The finite partitions of its parameters also represent the ambient contacts. -/

namespace Quadrisecants.Family
open Set Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] {L B : Set E}

theorem ParamArc.frontier_nonempty (A : ParamArc L)
    (op : IsOpen B) (h₀ : (0:E) ∈ B) (out : A.k A.b ∉ B) :
    (L ∩ frontier B).Nonempty := by
  have conn : IsPreconnected L := by
    rw [← A.image]
    exact isPreconnected_Icc.image _ A.cont
  by_contra hn
  have inc : closure B ∩ L ⊆ B := by
    intro y hy
    by_contra bad
    exact hn ⟨y,hy.2, by rw [op.frontier_eq]; exact ⟨hy.1,bad⟩⟩
  have sub := conn.subset_of_closure_inter_subset op ⟨0,A.zero_mem,h₀⟩ inc
  exact out (sub (A.image.subset ⟨A.b,right_mem_Icc.mpr (A.base.1.trans A.base.2),rfl⟩))

namespace LocalBox
variable [InnerProductSpace ℝ E] {δ : ℝ} (V : LocalBox L δ)

def contacts : Set ℝ := Icc V.A.a V.A.b ∩ V.A.k ⁻¹' frontier V.D.B

theorem contacts_image : V.A.k '' V.contacts = L ∩ frontier V.D.B := by
  rw [contacts, image_inter_preimage, V.A.image]

theorem frontier_nonempty : (L ∩ frontier V.D.B).Nonempty :=
  V.A.frontier_nonempty V.D.op V.D.zero_mem
    (fun h => V.last (ball_subset_closedBall (V.D.sub h)))

theorem contacts_nonempty : V.contacts.Nonempty := by
  have h := V.frontier_nonempty
  rw [← V.contacts_image, image_nonempty] at h
  exact h

theorem contacts_compact : IsCompact V.contacts :=
  isCompact_Icc.of_isClosed_subset
    (V.A.cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_frontier) inter_subset_left

theorem frontier_compact : IsCompact (L ∩ frontier V.D.B) := by
  rw [← V.contacts_image]
  exact V.contacts_compact.image_of_continuousOn (V.A.cont.mono inter_subset_left)

theorem continuous_contact : Continuous (fun x : V.contacts => V.A.k x) :=
  V.A.cont.comp_continuous continuous_subtype_val (fun x => x.property.1)

def contactPoint (x : V.contacts) : ↥(L ∩ frontier V.D.B) :=
  ⟨V.A.k x, V.contacts_image.subset (mem_image_of_mem V.A.k x.property)⟩

def contact_homeomorph : V.contacts ≃ₜ ↥(L ∩ frontier V.D.B) := by
  letI : CompactSpace V.contacts := isCompact_iff_compactSpace.mp V.contacts_compact
  have h : Function.Bijective V.contactPoint := by
    constructor
    · intro x y e
      exact Subtype.ext (V.A.inj x.property.1 y.property.1 (congrArg Subtype.val e))
    · intro z
      obtain ⟨t,ht,e⟩ := V.contacts_image.symm.subset z.property
      exact ⟨⟨t,ht⟩,Subtype.ext e⟩
  have hc : Continuous V.contactPoint := V.continuous_contact.subtype_mk _
  exact (Equiv.ofBijective _ h).toHomeomorphOfContinuousClosed hc hc.isClosedMap

def partitions : ContactSequence V.contacts :=
  letI : CompactSpace V.contacts := isCompact_iff_compactSpace.mp V.contacts_compact
  Classical.choice (ContactSequence.exists_sequence V.contacts)

theorem stage_nonempty (n : ℕ) : Nonempty (V.partitions.stage n) := by
  obtain ⟨x,hx⟩ := V.contacts_nonempty
  exact ⟨V.partitions.proj n ⟨x,hx⟩⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem contacts_totallyDisconnected : IsTotallyDisconnected V.contacts :=
  V.D.faces.frontier_parameters V.A V.wild

theorem frontier_totallyDisconnected : IsTotallyDisconnected (L ∩ frontier V.D.B) :=
  V.D.faces.frontier_contacts V.A V.wild

def limitHomeomorph : V.contacts ≃ₜ V.partitions.Limit :=
  letI : CompactSpace V.contacts := isCompact_iff_compactSpace.mp V.contacts_compact
  letI : TotallyDisconnectedSpace V.contacts :=
    totallyDisconnectedSpace_subtype_iff.mpr V.contacts_totallyDisconnected
  V.partitions.homeomorph

def ambient_limit : ↥(L ∩ frontier V.D.B) ≃ₜ V.partitions.Limit :=
  V.contact_homeomorph.symm.trans V.limitHomeomorph

theorem partitions_separate {x y : V.contacts} (hne : x ≠ y) :
    ∃ n, V.partitions.proj n x ≠ V.partitions.proj n y := by
  by_contra! h
  exact hne (V.limitHomeomorph.injective (Subtype.ext (funext h)))

theorem partitions_small {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∀ m ≥ n, ∀ x y : V.contacts, V.partitions.proj m x = V.partitions.proj m y →
      dist (x : ℝ) (y : ℝ) < ε ∧ dist (V.A.k x) (V.A.k y) < ε := by
  let _ : CompactSpace V.contacts := isCompact_iff_compactSpace.mp V.contacts_compact
  let _ : TotallyDisconnectedSpace V.contacts :=
    totallyDisconnectedSpace_subtype_iff.mpr V.contacts_totallyDisconnected
  obtain ⟨n,hn⟩ := V.partitions.small
    (continuous_subtype_val.prodMk V.continuous_contact) he
  refine ⟨n,fun m hm x y eq => ?_⟩
  exact max_lt_iff.mp (hn m hm x y eq)

end LocalBox
end
end Quadrisecants.Family
