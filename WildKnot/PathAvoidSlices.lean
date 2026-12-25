module

public import WildKnot.PathAvoidPlane
public import TauCeti.Topology.JordanCurve.Subcontinuum

@[expose] public section

/-!
# Paths in a convex open region avoiding an arbitrary embedded circle

Choose an affine plane through two prescribed points. Almost every parallel
plane in the sense of a countable exceptional set meets the knot in a
compact totally disconnected set. Move both points into one such plane
through their original open path components. The plane lemma finishes the
construction. No rectifiability or tameness of the embedding is assumed.
-/

namespace WildKnot.PathAvoid
open Set Topology TopologicalSpace TauCeti Metric Bornology
noncomputable section

theorem plane_join {a b : ℂ} {M E : Set ℂ} (hm : IsCompact M) (ht : IsTotallyDisconnected M)
    (he : IsOpen E) (ha : a ∈ E \ M) (hb : b ∈ E \ M)
    (path : JoinedIn E a b) : JoinedIn (E \ M) a b := by
  obtain ⟨p,hp⟩ := path
  obtain ⟨r,hbnd⟩ := (isCompact_range p.continuous).isBounded.subset_ball 0
  exact (plane_join_bounded hm ht (he.inter (isOpen_ball (x := (0:ℂ)) (ε := r)))
    (isBounded_ball.subset inter_subset_right)
    ⟨⟨ha.1,hbnd ⟨0,p.source⟩⟩,ha.2⟩ ⟨⟨hb.1,hbnd ⟨1,p.target⟩⟩,hb.2⟩
    ⟨p,fun t => ⟨hp t,hbnd (mem_range_self t)⟩⟩).mono
      (fun _ h => ⟨h.1.1,h.2⟩)

variable {X : Type} [TopologicalSpace X] [T2Space X] {K : Circle → X}

/-- For every real coordinate, outside a countable exceptional set the
level meets a Jordan curve in a totally disconnected set. -/
theorem countable_levels (hk : IsEmbedding K) {q : X → ℝ} (hc : Continuous q) :
    ∃ S : Set ℝ, S.Countable ∧
      ∀ t ∉ S, IsTotallyDisconnected (range K ∩ q ⁻¹' {t}) := by
  obtain ⟨s,hs,hd⟩ := exists_countable_dense Circle
  have hJ : IsJordanCurve (range K) := isJordanCurve_iff.mpr ⟨hk.toHomeomorph.symm⟩
  have cc := isCompact_range hk.continuous
  refine ⟨_,(hs.image K).image q,?_⟩
  intro t ht A hA hconn
  have ht' : closure A ⊆ range K ∩ q ⁻¹' {t} :=
    closure_minimal hA (cc.isClosed.inter (isClosed_singleton.preimage hc))
  have hs' : K '' s ⊆ range K \ closure A := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨mem_range_self _,fun h => ht ⟨_,⟨x,hx,rfl⟩,(ht' h).2⟩⟩
  intro x hx y hy
  refine hJ.subsingleton_of_subset_closure_sdiff (ht'.trans inter_subset_left)
    (cc.of_isClosed_subset isClosed_closure (ht'.trans inter_subset_left)) hconn.closure
    ?_ (subset_closure hx) (subset_closure hy)
  intro p hp
  apply closure_mono hs'
  apply image_closure_subset_closure_image hk.continuous
  obtain ⟨x,rfl⟩ := (ht' hp).1
  exact ⟨x,hd x,rfl⟩

variable [LocallyPathConnectedSpace X]

theorem parallel_join (hk : IsEmbedding K) {E : Set X} (he : IsOpen E)
    {x y : X} (hx : x ∈ E \ range K) (hy : y ∈ E \ range K)
    (q : X → ℝ) (hc : Continuous q)
    (F : ℝ → ℂ → X) (hF : ∀ t, IsClosedEmbedding (F t))
    (cF : ∀ z, Continuous (fun t => F t z)) (level : ∀ t z, q (F t z) = t)
    (cv : ∀ t, Convex ℝ (F t ⁻¹' E))
    (t₀ : ℝ) (a b : ℂ) (ha : F t₀ a = x) (hb : F t₀ b = y) :
    JoinedIn (E \ range K) x y := by
  have hK := isCompact_range hk.continuous
  have ho := he.sdiff hK.isClosed
  obtain ⟨S,hS,generic⟩ := countable_levels hk hc
  obtain ⟨t,ht,htx,hty⟩ := (hS.dense_compl ℝ).exists_mem_open
    (((ho.pathComponentIn x).preimage (cF a)).inter ((ho.pathComponentIn y).preimage (cF b)))
    ⟨t₀,show F t₀ a ∈ pathComponentIn (E \ range K) x from
      ha.symm ▸ mem_pathComponentIn_self hx,show F t₀ b ∈ pathComponentIn (E \ range K) y from
      hb.symm ▸ mem_pathComponentIn_self hy⟩
  have px : JoinedIn (E \ range K) x (F t a) := htx
  have py : JoinedIn (E \ range K) y (F t b) := hty
  have c := (hF t).isCompact_preimage hK
  have d : IsTotallyDisconnected (F t ⁻¹' range K) := by
    apply (hF t).isEmbedding.isTotallyDisconnected_image.mp
    intro s sub hpre
    refine generic t ht s ?_ hpre
    intro w hw
    obtain ⟨z,hz,rfl⟩ := sub hw
    exact ⟨hz,level t z⟩
  have ha' : a ∈ F t ⁻¹' E := px.target_mem.1
  have hb' : b ∈ F t ⁻¹' E := py.target_mem.1
  have j := plane_join c d (he.preimage (hF t).continuous)
    ⟨ha',px.target_mem.2⟩ ⟨hb',py.target_mem.2⟩
    (((cv t).isPathConnected ⟨a,ha'⟩).joinedIn a ha' b hb')
  apply px.trans
  refine JoinedIn.trans ?_ py.symm
  exact (j.map (hF t).continuous.continuousOn).mono (by rintro _ ⟨p,hp,rfl⟩; exact hp)

end
end WildKnot.PathAvoid
