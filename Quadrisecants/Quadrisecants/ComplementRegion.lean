import Quadrisecants.ComplementDegrees
import Quadrisecants.ConePatchPaths

/-! The open union used for excision is the complement of the
image of the exterior parameters, even when this set has gaps. -/

namespace Quadrisecants.Family.ArcRegion
open Set Quadrisecants.Complement
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Set E} {A : ParamArc L} (X : ArcRegion A)

abbrev obstacle := A.k '' X.exterior

theorem compact_interval : IsCompact X.I := by
  obtain ⟨a,b,_,e⟩ := X.interval
  rw [e]
  exact isCompact_Icc

theorem continuous : ContinuousOn A.k X.I := A.cont.mono X.sub

theorem compact : IsCompact X.J := by
  have h := X.compact_interval.image_of_continuousOn X.continuous
  rwa [X.image] at h

theorem preconnected : IsPreconnected X.J := by
  obtain ⟨a,b,_,e⟩ := X.interval
  have p : IsPreconnected X.I := by rw [e]; exact isPreconnected_Icc
  have h := p.image _ X.continuous
  rwa [X.image] at h

theorem ext_sub : X.exterior ⊆ X.I := sdiff_subset

theorem compact_exterior : IsCompact X.exterior := by
  obtain ⟨V,hV,e⟩ := continuousOn_iff'.mp X.continuous X.O X.op
  have eq : X.exterior = X.I ∩ Vᶜ := by
    ext t
    have h : t ∈ A.k ⁻¹' X.O ∩ X.I ↔ t ∈ V ∩ X.I := by rw [e]
    simp only [mem_inter_iff] at h
    change (t ∈ X.I ∧ t ∉ A.k ⁻¹' X.O) ↔ t ∈ X.I ∧ t ∉ V
    tauto
  rw [eq]
  exact X.compact_interval.inter_right hV.isClosed_compl

theorem compact_obstacle : IsCompact X.obstacle :=
  X.compact_exterior.image_of_continuousOn (X.continuous.mono X.ext_sub)

theorem obstacle_sub : X.obstacle ⊆ X.J := (image_mono X.ext_sub).trans X.image.subset

theorem cover : X.obstacleᶜ = X.O ∪ X.Jᶜ := by
  ext x
  constructor
  · intro h
    by_cases h' : x ∈ X.O
    · exact Or.inl h'
    refine Or.inr (fun hx => ?_)
    obtain ⟨s,hs,rfl⟩ := X.image.symm.subset hx
    exact h ⟨s,⟨hs,h'⟩,rfl⟩
  · rintro (h|h) e
    · obtain ⟨t,ht,rfl⟩ := e
      exact ht.2 h
    exact h (X.obstacle_sub e)

def toObstacle : C(↥X.exterior, ↥X.obstacle) :=
  ⟨fun t => ⟨A.k t,mem_image_of_mem _ t.property⟩,by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp (X.continuous.mono X.ext_sub)⟩

variable {F : Groups E} (D : Degrees F)

def degree (w : F.H X.obstacleᶜ) : LocallyConstant X.exterior ℤ where
  toFun t := D.atPoint (A.k t) (mem_image_of_mem _ t.property) w
  isLocallyConstant := (D.locally_constant X.compact_obstacle w).comp_continuous X.toObstacle.continuous

end
end Quadrisecants.Family.ArcRegion
