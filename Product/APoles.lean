module

public import Product.ATransition
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
public import Mathlib.Topology.Covering.FundamentalGroupCircle

@[expose] public section

/-! Local stereographic charts for embeddings of products with a circle.
Each member of the path misses some pole. Compactness of the source makes
that same pole usable over an interval, and connectedness joins the local
comparisons. No pole need work for the entire path. -/

namespace WildKnot.Poles
open Set Topology Filter unitInterval
noncomputable section

abbrev Sphere (k : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+4))) 1)
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin (k+3))

variable {k : ℕ}

def chart (p : Sphere k) : {x : Sphere k // x ≠ p} ≃ₜ E k := by
  letI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k+4))) = (k+3) + 1) := ⟨by simp⟩
  exact (Homeomorph.setCongr (stereographic'_source (n := k+3) p).symm).trans
    ((stereographic' (k+3) p).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr (stereographic'_target (n := k+3) p)).trans
        (Homeomorph.Set.univ (E k))))

def includeAt (p : Sphere k) : C(E k,Sphere k) :=
  ⟨fun x => ((chart p).symm x).val,continuous_subtypeVal.comp (chart p).symm.continuous⟩

theorem includeAt_open (p : Sphere k) : IsOpenEmbedding (includeAt p) :=
  (isOpen_ne_fun continuous_id (continuous_const (y := p))).isOpenEmbedding_subtypeVal.comp
    (chart p).symm.isOpenEmbedding

theorem includeAt_range (p : Sphere k) : range (includeAt p) = {x | x ≠ p} := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ((chart p).symm y).property
  · exact fun h => ⟨chart p ⟨x,h⟩,congrArg (fun y => y.val) ((chart p).symm_apply_apply _)⟩

variable {F : Type} [TopologicalSpace F]

/-- The projection to the circle distinguishes loops of winding number
zero and one, so the image cannot fill a simply connected sphere. -/
theorem exists_pole (K : C(Circle × F,Sphere k)) (h : IsEmbedding K) :
    ∃ p, p ∉ range K := by
  by_contra! hs
  have : SimplyConnectedSpace (Sphere k) :=
    TauCeti.simplyConnectedSpace_sphere_of_lt_finrank (by simp) 0 zero_le_one
  let e : (Angle × F) ≃ₜ Sphere k :=
    (Placement.param.symm.prodCongr (Homeomorph.refl F)).trans
      (h.toHomeomorph.trans ((Homeomorph.setCongr (eq_univ_of_forall hs)).trans
        (Homeomorph.Set.univ _)))
  have : SimplyConnectedSpace (Angle × F) := e.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨x,y⟩ := (inferInstance : Nonempty (Angle × F))
  let a := AddCircle.zsmulLoop 1 0 0
  let b := AddCircle.zsmulLoop 1 0 1
  have hab : Path.Homotopic a b :=
    (SimplyConnectedSpace.paths_homotopic (a.prod (Path.refl y)) (b.prod (Path.refl y))).map
      ContinuousMap.fst
  let w (d : Path.Homotopic.Quotient ((0 : ℝ) : Angle) ((0 : ℝ) : Angle)) :=
    AddCircle.windingNumber (p := 1) (FundamentalGroup.fromPath d)
  have eq : (0 : ℤ) = 1 :=
    calc
    _ = w (.mk a) := (AddCircle.windingNumber_zsmulLoop (p := 1) 0 0).symm
    _ = w (.mk b) := congrArg w (Quotient.sound hab)
    _ = _ := AddCircle.windingNumber_zsmulLoop (p := 1) 0 1
  exact zero_ne_one eq

theorem exists_chart (K : C(Circle × F,Sphere k)) (h : IsEmbedding K) :
    ∃ i : C(E k,Sphere k), IsOpenEmbedding i ∧ range K ⊆ range i := by
  obtain ⟨p,hp⟩ := exists_pole K h
  refine ⟨includeAt p,includeAt_open p,?_⟩
  rw [includeAt_range]
  exact fun x hx e => hp (e ▸ hx)

section Subdivision
variable {N S Z : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [TopologicalSpace S] [TopologicalSpace Z]

/-- Express a path in the coordinates of a fixed open chart. -/
theorem in_chart (f : C(I,C(N,S))) (he : ∀ t, IsEmbedding (f t))
    (i : C(Z,S)) (hi : IsOpenEmbedding i) (hc : ∀ t, range (f t) ⊆ range i) :
    ∃ g : C(I,C(N,Z)), (∀ t, IsEmbedding (g t)) ∧ ∀ t, i.comp (g t) = f t := by
  let e := hi.isEmbedding.toHomeomorph
  let G : C(I × N,Z) := ⟨fun x => e.symm ⟨f x.1 x.2,hc _ (mem_range_self _)⟩,
    e.symm.continuous.comp (f.uncurry.continuous.subtype_mk _)⟩
  have eq (t) : i.comp (G.curry t) = f t :=
    ContinuousMap.ext fun x => congrArg (fun y : ↥(range i) => y.val)
      (e.apply_symm_apply ⟨_,hc t (mem_range_self x)⟩)
  refine ⟨G.curry,fun t => IsEmbedding.of_comp (G.curry t).continuous i.continuous ?_,eq⟩
  change IsEmbedding (i.comp (G.curry t))
  rw [eq]
  exact he t

/-- A transitive relation which holds along paths in one coordinate
neighborhood holds along any path with such neighborhoods locally. -/
theorem subdivide (f : C(I,C(N,S))) (he : ∀ t, IsEmbedding (f t))
    (hc : ∀ t, ∃ i : C(Z,S), IsOpenEmbedding i ∧ range (f t) ⊆ range i)
    (R : C(N,S) → C(N,S) → Prop)
    (hr : ∀ K : C(N,S), IsEmbedding K → R K K)
    (ht : ∀ {K L M : C(N,S)}, IsEmbedding K → IsEmbedding L → IsEmbedding M → R K L → R L M → R K M)
    (hs : ∀ i : C(Z,S), IsOpenEmbedding i → ∀ g : C(I,C(N,Z)),
      (∀ t, IsEmbedding (g t)) → R (i.comp (g 0)) (i.comp (g 1))) :
    R (f 0) (f 1) := by
  have near (t : I) : ∀ᶠ s in 𝓝 t, R (f t) (f s) ∧ R (f s) (f t) := by
    obtain ⟨i,hi,h⟩ := hc t
    have nb : ∀ᶠ s in 𝓝 t, ∀ x ∈ (univ : Set N), f s x ∈ range i := by
      apply isCompact_univ.eventually_forall_of_forall_eventually
      intro x _
      exact f.uncurry.continuous.continuousAt
        (hi.isOpen_range.mem_nhds (h (mem_range_self x)))
    obtain ⟨l,u,ht,hu,sub⟩ := exists_Icc_mem_subset_of_mem_nhds nb
    have step (v w : I) (hv : v ∈ Icc l u) (hw : w ∈ Icc l u) : R (f v) (f w) := by
      let g : C(I,C(N,S)) := ⟨fun x => f (Icc.convexComb v w x),
        f.continuous.comp (Icc.continuous_convexComb v w)⟩
      have hw' (x : I) : Icc.convexComb v w x ∈ Icc l u := by
        rcases le_total v w with hy|hy
        · exact ⟨hv.1.trans (Icc.le_convexComb hy x), (Icc.convexComb_le hy x).trans hw.2⟩
        rw [← Icc.convexComb_symm]
        exact ⟨hw.1.trans (Icc.le_convexComb hy _), (Icc.convexComb_le hy _).trans hv.2⟩
      obtain ⟨a,ha,eq⟩ := in_chart g (fun _ => he _) i hi
        (fun x => range_subset_iff.mpr (fun y => sub (hw' x) y trivial))
      have hh := hs i hi a ha
      rw [eq,eq] at hh
      change R (f (Icc.convexComb v w 0)) (f (Icc.convexComb v w 1)) at hh
      rw [Icc.convexComb_zero,Icc.convexComb_one] at hh
      exact hh
    filter_upwards [hu] with s h'
    exact ⟨step _ _ ht h',step _ _ h' ht⟩
  let A := {t | R (f 0) (f t)}
  have cl : IsClopen A := by
    constructor
    · apply isOpen_compl_iff.mp
      refine isOpen_iff_mem_nhds.mpr fun t h => ?_
      filter_upwards [near t] with s h'
      exact fun H => h (ht (he 0) (he s) (he t) H h'.2)
    · refine isOpen_iff_mem_nhds.mpr fun t h => ?_
      filter_upwards [near t] with s h'
      exact ht (he 0) (he t) (he s) h h'.1
  have h : (1 : I) ∈ A := by
    rw [cl.eq_univ ⟨0,hr _ (he 0)⟩]
    exact trivial
  exact h

end Subdivision
end
end WildKnot.Poles
