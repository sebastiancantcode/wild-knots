import Quadrisecants.ComplementRegion
import Quadrisecants.ComplementMV

/-!
# Differences of degrees compute first homology

For O open convex and J an embedded compact subarc, use the two open
sets O and Jᶜ. Their intersection is O minus J. Their union is the
complement of the exterior part of J. Exactness gives the evaluation
formula and proves both directions of its kernel criterion.
-/

namespace Quadrisecants.Family.ArcRegion
open Set Quadrisecants.Complement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {L : Set E} {A : ParamArc L} (X : ArcRegion A)
  {F G : Groups E} (M : MV F G) (D : Degrees F)

abbrev connect := M.bd X.cover

include D in
theorem onto : Function.Surjective (X.connect M) := by
  intro x
  have h : Subsingleton (G.H X.Jᶜ) := by
    have u := M.arc_acyclic D X.compact_interval X.continuous (A.inj.mono X.sub)
    rwa [X.image] at u
  exact M.exact₁ X.cover X.op X.compact.isClosed.isOpen_compl x
    ((M.convex₁ X.op X.cv).elim _ _) (h.elim _ _)

theorem zero_iff (w : F.H X.obstacleᶜ) : X.connect M w = 0 ↔
    ∃ c : ℤ, ∀ t, X.degree D w t = c := by
  rw [connect, M.exact₂ X.cover X.op X.compact.isClosed.isOpen_compl]
  constructor
  · rintro ⟨a,b,rfl⟩
    rw [(M.convex₂ X.op X.cv).elim a 0, map_zero,zero_add]
    let _ : PreconnectedSpace ↥X.J := isPreconnected_iff_preconnectedSpace.mp X.preconnected
    obtain ⟨c,hc⟩ := (D.locally_constant X.compact b).exists_eq_const
    refine ⟨c,fun t => ?_⟩
    have ht : A.k t ∈ X.obstacle := mem_image_of_mem _ t.property
    exact (D.at_res X.obstacle_sub (A.k t) ht b).trans
      (congrFun hc ⟨_,X.obstacle_sub ht⟩)
  · rintro ⟨c,hc⟩
    obtain ⟨v,hv⟩ := D.constant X.compact c
    refine ⟨0,v,?_⟩
    rw [map_zero, zero_add]
    apply D.determined X.compact_exterior (X.continuous.mono X.ext_sub)
      (A.inj.mono (X.ext_sub.trans X.sub))
    rintro _ ⟨t,ht,rfl⟩
    exact (D.at_res X.obstacle_sub _ (mem_image_of_mem A.k ht) v).trans
      ((hv _ _).trans (hc ⟨t,ht⟩).symm)

theorem compare (v w : F.H X.obstacleᶜ) (eq : X.connect M v = X.connect M w) :
    ∃ c : ℤ, ∀ t, X.degree D v t = X.degree D w t + c := by
  obtain ⟨c,hc⟩ := (X.zero_iff M D (v - w)).mp (by rw [map_sub,eq,sub_self])
  refine ⟨c,fun t => ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact (map_sub (D.atPoint (A.k t) (mem_image_of_mem A.k t.property)) v w).symm.trans (hc t)

end
end Quadrisecants.Family.ArcRegion
