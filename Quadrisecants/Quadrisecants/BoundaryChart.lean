import Quadrisecants.SpherePlane
import Quadrisecants.Normalize
import Quadrisecants.ChartSquare

/-! A rectangular chart around a compact part of an open spherical arc.
Straightening the arc fixes the horizontal parameter. Compactness allows
one common transverse width away from the forbidden set. -/

namespace Quadrisecants.Separator

open Set Realize Metric

private theorem rectangle {X : Type*} [TopologicalSpace X] [T2Space X]
    (g : ℂ → X) (cg : Continuous g) (ig : Function.Injective g) {F C : Set X}
    (hf : IsCompact F) (hdis : Disjoint ((g ∘ Complex.ofReal) '' Ioo (-1) 1) F)
    (hk : IsCompact C) (hsub : C ⊆ (g ∘ Complex.ofReal) '' Ioo (-1) 1) :
    ∃ c > (0 : ℝ), ∃ d > (0 : ℝ),
      (∀ z ∈ C, ∃ x : Coord, |(x : ℝ)| < 1 ∧ g ⟨c * x, d * (Sided.zero : ℝ)⟩ = z) ∧
      ∀ x y : Coord, (g ⟨c * x, d * y⟩ ∈ (g ∘ Complex.ofReal) '' Icc (-1) 1 ∪ F ↔
        y = Sided.zero) := by
  let j := g ∘ Complex.ofReal
  have ij : Function.Injective j := ig.comp Complex.ofReal_injective
  let A := Icc (-1 : ℝ) 1 ∩ j ⁻¹' C
  have kA : IsCompact A :=
    isCompact_Icc.inter_right (hk.isClosed.preimage (cg.comp Complex.continuous_ofReal))
  obtain ⟨t,ht,hmax⟩ := (kA.insert 0).exists_isMaxOn (insert_nonempty _ _) continuous_abs.continuousOn
  have ht' : |t| < 1 := by
    rcases mem_insert_iff.mp ht with rfl | ht
    · simp
    obtain ⟨s,hs,he⟩ := hsub ht.2
    have : s = t := ij he
    exact abs_lt.mpr (this ▸ hs)
  obtain ⟨c,hct,hc⟩ := exists_between ht'
  have cp := (abs_nonneg _).trans_lt hct
  let U := (fun p : ℝ × ℝ => g ⟨p.1,p.2⟩) ⁻¹' Fᶜ
  have ho : IsOpen U := hf.isClosed.isOpen_compl.preimage
    (cg.comp Complex.equivRealProdCLM.symm.continuous)
  have sub : Icc (-c) c ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have h0 : y = 0 := hy
    subst y
    exact disjoint_left.mp hdis ⟨x,abs_lt.mp ((abs_le.mpr hx).trans_lt hc),rfl⟩
  obtain ⟨L,R,_,hR,hL,h0,hLR⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton ho sub
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp (hR.mem_nhds (singleton_subset_iff.mp h0))
  let d := ε / 2
  have dp : 0 < d := half_pos hε
  have bound (x : Coord) {r : ℝ} (hr : 0 < r) : |r * (x : ℝ)| ≤ r := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.mpr x.property)
  refine ⟨c,cp,d,dp,?_,?_⟩
  · intro z hz
    obtain ⟨s,hs,rfl⟩ := hsub hz
    have hsc : |s| < c := (hmax (mem_insert_of_mem _ ⟨Ioo_subset_Icc_self hs,hz⟩)).trans_lt hct
    have hsq : |s / c| < 1 := by
      rw [abs_div,abs_of_pos cp]
      exact (div_lt_one cp).mpr hsc
    refine ⟨⟨s / c,abs_le.mp hsq.le⟩,hsq,?_⟩
    change g ⟨c * (s / c), d * 0⟩ = g (s : ℂ)
    rw [mul_div_cancel₀ _ cp.ne',mul_zero]
    rfl
  · intro x y
    have hy : d * (y : ℝ) ∈ R := by
      apply hball
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      exact (bound y dp).trans_lt (half_lt_self hε)
    have hn : g ⟨c * x,d * y⟩ ∉ F :=
      hLR (show (c * (x : ℝ),d * (y : ℝ)) ∈ L ×ˢ R from
        ⟨hL (abs_le.mp (bound x cp)),hy⟩)
    constructor
    · intro h
      obtain ⟨s,_,he⟩ := h.resolve_right hn
      have he' : (s : ℂ) = ⟨c * x, d * y⟩ := ig he
      have him : 0 = d * (y : ℝ) := congrArg Complex.im he'
      exact Subtype.ext ((mul_eq_zero.mp him.symm).resolve_left dp.ne')
    · rintro rfl
      refine Or.inl ⟨c * x,abs_le.mp ((bound x cp).trans hc.le),?_⟩
      change g ((c * (x : ℝ) : ℝ) : ℂ) = g ⟨c * x,d * 0⟩
      rw [mul_zero]
      rfl

private theorem scale {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ K : ℂ ≃ₜ ℂ, ∀ x y : Coord,
      K ⟨2 * (x : ℝ),1 * (y : ℝ)⟩ = ⟨c * x,d * y⟩ := by
  let P := Complex.equivRealProdCLM.toHomeomorph
  let A := affineHomeomorph (c / 2) 0 (half_pos hc).ne'
  let B := affineHomeomorph d 0 hd.ne'
  refine ⟨(P.trans (A.prodCongr B)).trans P.symm,?_⟩
  intro x y
  apply P.injective
  rw [Homeomorph.trans_apply,P.apply_symm_apply]
  change (c / 2 * (2 * (x : ℝ)) + 0, d * (1 * (y : ℝ)) + 0) = (c * x,d * y)
  apply Prod.ext <;> dsimp <;> ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem boundary_chart (hd : Module.finrank ℝ E = 3) (hs : Slit.Straightening)
    {a : ℝ → sphere (0:E) 1} {u v : ℝ} (hu : u < v) (hc : ContinuousOn a (Icc u v))
    (hi : InjOn a (Icc u v)) {F C : Set (sphere (0:E) 1)}
    (hf : IsCompact F) (hdis : Disjoint (a '' Ioo u v) F)
    (hk : IsCompact C) (hsub : C ⊆ a '' Ioo u v) :
    ∃ φ : Coord → Coord → sphere (0:E) 1,
      Cone.Chart (fun x y => (φ x y : E)) ∧
      (∀ z ∈ C, ∃ x : Coord, |(x:ℝ)| < 1 ∧ φ x Sided.zero = z) ∧
      ∀ x y, (φ x y ∈ a '' Icc u v ∪ F ↔ y = Sided.zero) := by
  obtain ⟨e,ht,hm⟩ := Slit.sphere_plane hd hu a hc hi
  have hpos : 0 < (v - u) / 2 := half_pos (sub_pos.mpr hu)
  let p := affineHomeomorph ((v - u) / 2) ((v + u) / 2) hpos.ne'
  have hp : p '' Icc (-1) 1 = Icc u v := by
    unfold p
    rw [affineHomeomorph_image_Icc _ _ _ _ hpos]
    congr 1 <;> ring
  have hpo : p '' Ioo (-1) 1 = Ioo u v := by
    unfold p
    rw [affineHomeomorph_image_Ioo _ _ _ _ hpos]
    congr 1 <;> ring
  have mp : MapsTo p (Icc (-1) 1) (Icc u v) := mapsTo_iff_image_subset.mpr hp.subset
  obtain ⟨H,hH⟩ := hs ((e ∘ a) ∘ p)
    ((e.continuousOn.comp hc hm).comp p.continuous.continuousOn mp)
    ((e.injOn.comp hi hm).comp p.injective.injOn mp)
  let g := e.symm ∘ H.symm
  have full (z : ℂ) : z ∈ e.target := ht.symm ▸ mem_univ _
  have cg : Continuous g :=
    (continuous_iff_continuousAt.mpr (fun z => e.continuousAt_symm (full z))).comp H.symm.continuous
  have ig : Function.Injective g := fun _ _ he =>
    H.symm.injective (e.symm.injOn (full _) (full _) he)
  have heq : EqOn (g ∘ Complex.ofReal) (a ∘ p) (Icc (-1) 1) := by
    intro t ht'
    change e.symm (H.symm (t : ℂ)) = a (p t)
    rw [← hH t ht',H.symm_apply_apply]
    exact e.left_inv (hm (mp ht'))
  have ho : (g ∘ Complex.ofReal) '' Ioo (-1) 1 = a '' Ioo u v := by
    rw [image_congr (heq.mono Ioo_subset_Icc_self),image_comp,hpo]
  have hcl : (g ∘ Complex.ofReal) '' Icc (-1) 1 = a '' Icc u v := by
    rw [image_congr heq,image_comp,hp]
  rw [← ho] at hdis hsub
  obtain ⟨c,hc',d,hd',hC,haxis⟩ := rectangle g cg ig hf hdis hk hsub
  obtain ⟨K,hK⟩ := scale hc' hd'
  let φ := fun x y : Coord => g ⟨c * x,d * y⟩
  rw [← hcl]
  refine ⟨φ,?_,hC,haxis⟩
  have eq : (fun x y => (φ x y : E)) = Slit.chartSquare e (H.trans K.symm) 1 := by
    funext x y
    change (g ⟨c * x,d * y⟩ : E) = (g (K ⟨2 * (x : ℝ),1 * (y : ℝ)⟩) : E)
    rw [hK]
  rw [eq]
  exact Slit.chartSquare_chart _ _ _ ht (.inl rfl)

end Quadrisecants.Separator
