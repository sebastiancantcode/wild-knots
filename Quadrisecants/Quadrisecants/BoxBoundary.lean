import Quadrisecants.ConePatchPaths
import Mathlib.Analysis.Convex.GaugeRescale

/-!
The frontier of a convex box maps to a sphere by an ambient homeomorphism.
This lets us apply the same avoidance theorem to the entire transformed arc.
-/

namespace Quadrisecants.Family
open Set Metric

theorem ParamArc.frontier_connected {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K B : Set E} (A : ParamArc K)
    (hd : Module.finrank ℝ E = 3) (op : IsOpen B) (cv : Convex ℝ B)
    (ne : B.Nonempty) (co : IsCompact (closure B)) :
    IsPathConnected (frontier B \ K) := by
  obtain ⟨h,_,_,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    cv (op.interior_eq.symm ▸ ne) (co.isBounded.subset subset_closure)
  apply h.isPathConnected_image.mp
  rw [image_sdiff h.injective,hf,← A.image,image_image]
  exact sphere_avoid hd isCompact_Icc (h.continuous.comp_continuousOn A.cont)
    (fun _ hx _ hy eq => A.inj hx hy (h.injective eq)) 0 zero_lt_one

namespace BoxBoundary

/-- For an open cover by inside and outside, connectedness of the overlap
and of the whole space implies connectedness of the outside. -/
theorem outside_connected {E : Type*} [TopologicalSpace E] [LocallyPathConnectedSpace E]
    {A V T : Set E} (oa : IsOpen A) (ov : IsOpen V) (ot : IsOpen T)
    (sub : A ⊆ T) (cover : T ⊆ A ∪ V) (ct : IsPathConnected T)
    (meet : IsPathConnected (A ∩ V)) : IsPathConnected (T ∩ V) := by
  have inc : A ∩ V ⊆ T ∩ V := fun _ h => ⟨sub h.1,h.2⟩
  apply (ot.inter ov).isConnected_iff_isPathConnected.mp
  refine ⟨meet.nonempty.mono inc, ?_⟩
  intro P Q op oq cov hP hQ
  have go {U W : Set E} (ou : IsOpen U) (ow : IsOpen W)
      (hu : ((A ∩ V) ∩ U).Nonempty) (hw : ((T ∩ V) ∩ W).Nonempty)
      (h : T ∩ V ⊆ U ∪ W) : ((T ∩ V) ∩ (U ∩ W)).Nonempty := by
    have h' : T ⊆ (A ∪ U) ∪ (V ∩ W) := by
      intro x hx
      rcases cover hx with xa | xv
      · exact Or.inl (Or.inl xa)
      rcases h ⟨hx,xv⟩ with xu | xw
      · exact Or.inl (Or.inr xu)
      · exact Or.inr ⟨xv,xw⟩
    have hua : (T ∩ (A ∪ U)).Nonempty := by
      obtain ⟨a,⟨aa,_⟩,ha⟩ := hu
      exact ⟨a,sub aa,Or.inr ha⟩
    obtain ⟨b,⟨bt,bv⟩,bw⟩ := hw
    obtain ⟨x,xt,xa,xv,xw⟩ := ct.isConnected.isPreconnected _ _ (oa.union ou)
      (ov.inter ow) h' hua ⟨b,bt,bv,bw⟩
    rcases xa with xa | xu
    · obtain ⟨z,hz,hw⟩ := meet.isConnected.isPreconnected _ _ ou ow (inc.trans h) hu
        ⟨x,⟨xa,xv⟩,xw⟩
      exact ⟨z,inc hz,hw⟩
    exact ⟨x,⟨xt,xv⟩,xu,xw⟩
  obtain ⟨x,hx⟩ := meet.nonempty
  rcases cov (inc hx) with xp | xq
  · exact go op oq ⟨x,hx,xp⟩ hQ cov
  · rw [inter_comm P Q]
    exact go oq op ⟨x,hx,xq⟩ hP (union_comm P Q ▸ cov)

end BoxBoundary
end Quadrisecants.Family
