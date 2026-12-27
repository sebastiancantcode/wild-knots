module

public import Product.Charts

@[expose] public section
variable {WZ : Type} [NormedAddCommGroup WZ] [NormedSpace ℝ WZ]
set_option linter.unusedSectionVars false

/-!
# Extending a small track motion

On the track there is a canonical displacement from slice t to slice u.
It vanishes when t = u. Extend it by zero on the diagonal and off a
compact neighborhood of the original knot, then use Tietze and radial
projection to keep the extension small. Only the track itself has to be
embedded.
-/

namespace WildKnot.ProductTrack
open Set Topology Filter unitInterval
noncomputable section

variable {N : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
variable [FiniteDimensional ℝ WZ]

/-- Extend a bounded vector field prescribed on an embedded closed set
and vanishing on its overlap with a second closed set. -/
private theorem extend {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace X]
    {e : Y → X} (he : IsClosedEmbedding e) {A : Set X} (hA : IsClosed A)
    (d : C(Y, WZ)) (hz : ∀ y, e y ∈ A → d y = 0)
    {r : ℝ} (hr : 0 < r) (hd : ∀ y, ‖d y‖ ≤ r) :
    ∃ D : C(X, WZ), (∀ y, D (e y) = d y) ∧ (∀ x ∈ A, D x = 0) ∧ ∀ x, ‖D x‖ ≤ r := by
  classical
  let i := he.isEmbedding.toHomeomorph.symm
  let v (x : X) := if h : x ∈ range e then d (i ⟨x,h⟩) else 0
  have ev (y : Y) : v (e y) = d y := by
    simp only [v, dite_eq_left (mem_range_self y),i,IsEmbedding.toHomeomorph_symm_apply]
  have av : EqOn v (fun _ => 0) A := by
    intro x hx
    by_cases h : x ∈ range e
    · obtain ⟨y,rfl⟩ := h
      exact (ev y).trans (hz y hx)
    · exact dite_eq_right h
  have cv : ContinuousOn v (range e) := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply (d.continuous.comp i.continuous).congr
    intro x
    change d (i x) = v x.val
    unfold v
    rw [dite_eq_left x.property]
  have hc := cv.union_of_isClosed (continuousOn_const.congr av) he.isClosed_range hA
  let : TietzeExtension WZ := .of_homeo (Module.finBasis ℝ WZ).equivFun.toContinuousLinearEquiv.toHomeomorph
  let w : C(↥(range e ∪ A),WZ) := ⟨_,hc.domRestrict⟩
  obtain ⟨F,hF⟩ := w.exists_restrict_eq (he.isClosed_range.union hA)
  have eq (x : X) (hx : x ∈ range e ∪ A) : F x = v x :=
    DFunLike.congr_fun hF ⟨x,hx⟩
  let p (x : X) := r / max r ‖F x‖
  have hp (x : X) : 0 < max r ‖F x‖ := hr.trans_le (le_max_left _ _)
  let D : C(X, WZ) := ⟨fun x => p x • F x, (continuous_const.div
    (continuous_const.max F.continuous.norm) (fun x => (hp x).ne')).smul F.continuous⟩
  have same (x : X) (h : ‖F x‖ ≤ r) : D x = F x := by
    change (r / max r ‖F x‖) • F x = F x
    rw [max_eq_left h,div_self hr.ne',one_smul]
  refine ⟨D,fun y => ?_,fun x hx => ?_,fun x => ?_⟩
  · have h := (eq _ (Or.inl (mem_range_self y))).trans (ev y)
    exact (same _ (h.symm ▸ hd y)).trans h
  · have h := (eq x (Or.inr hx)).trans (av hx)
    change p x • F x = 0
    rw [h,smul_zero]
  · change ‖(r / max r ‖F x‖) • F x‖ ≤ r
    rw [norm_smul,Real.norm_of_nonneg (div_pos hr (hp x)).le,div_mul_eq_mul_div,
      div_le_iff₀ (hp x)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

/-- A uniform modulus on a compact neighborhood in the axis domain. -/
private theorem small_angle (q : Charts.AngularAxis WZ) {S : Set WZ} (hc : IsCompact S)
    (hs : S ⊆ q.domain) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ v : WZ, ‖v‖ < r → ∀ x ∈ S, dist (q.angle (v+x)) (q.angle x) < η := by
  have h : ∀ᶠ v : WZ in 𝓝 0, ∀ x ∈ S, dist (q.angle (v+x)) (q.angle x) < η := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    have ha := q.continuousAt (hs hx)
    have hd : ContinuousAt (fun p : WZ × WZ => dist (q.angle (p.1+p.2))
        (q.angle p.2)) (0,x) :=
      (ha.comp_of_eq (continuousAt_fst.add continuousAt_snd) (zero_add x)).dist
        (ha.comp_of_eq continuousAt_snd rfl)
    exact hd.eventually_lt continuousAt_const (by simpa)
  simpa only [Metric.eventually_nhds_iff,dist_zero_right] using h

/-- A whole short path of knots stays in the chosen neighborhood. -/
private theorem nearby (K : C(N,WZ)) {U : Set WZ} (ho : IsOpen U) (hk : range K ⊆ U) :
    ∃ ε > 0, ∀ L : C(N,WZ), dist L K < ε → ∀ z, L z ∈ U := by
  have h : ∀ᶠ L in 𝓝 K, ∀ z ∈ (univ : Set N), L z ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro z _
    have he : ContinuousAt (fun p : C(N,WZ) × N => p.1 p.2) (K,z) :=
      continuous_eval.continuousAt
    exact he.tendsto.eventually (ho.eventually_mem (hk (mem_range_self z)))
  simpa only [Metric.eventually_nhds_iff,forall_mem_univ] using h

theorem displacement (f : C(I, C(N,WZ))) (he : ∀ t, IsEmbedding (f t))
    {U : Set WZ} (ho : IsOpen U) (hf : ∀ t z, f t z ∈ U)
    {r : ℝ} (hr : 0 < r) (hd : ∀ t u z, dist (f u z) (f t z) ≤ r) :
    ∃ D : C((I × I) × WZ,WZ),
      (∀ t u z, D ((t,u),f t z) = f u z - f t z) ∧
      (∀ t u x, t = u ∨ x ∉ U → D ((t,u),x) = 0) ∧
      ∀ y, ‖D y‖ ≤ r := by
  let e (p : (I × I) × N) := (p.1, f p.1.1 p.2)
  have ce : Continuous e := by unfold e; fun_prop
  have ie : Function.Injective e := by
    rintro ⟨a,z⟩ ⟨b,w⟩ h
    have hab : a = b := congrArg Prod.fst h
    subst b
    have hzw : z = w := (he a.1).injective (congrArg Prod.snd h)
    rw [hzw]
  let d : C((I × I) × N, WZ) := ⟨fun p => f p.1.2 p.2 - f p.1.1 p.2,by fun_prop⟩
  let A : Set ((I × I) × WZ) := {p | p.1.1 = p.1.2} ∪ {p | p.2 ∉ U}
  have hA : IsClosed A :=
    (isClosed_eq (continuous_fst.fst) (continuous_fst.snd)).union
      (ho.isClosed_compl.preimage continuous_snd)
  have hz : ∀ y, e y ∈ A → d y = 0 := by
    rintro ⟨⟨t,u⟩,z⟩ (h|h)
    · change t = u at h
      change f u z - f t z = 0
      rw [h,sub_self]
    · exact (h (hf t z)).elim
  have hb (p : (I × I) × N) : ‖d p‖ ≤ r := by
    change ‖f p.1.2 p.2 - f p.1.1 p.2‖ ≤ r
    rw [← dist_eq_norm]
    exact hd _ _ _
  obtain ⟨D,hD,h0,hr'⟩ := extend (ce.isClosedEmbedding ie) hA d hz hr hb
  exact ⟨D,fun t u z => hD ((t,u),z),fun t u x => h0 ((t,u),x),hr'⟩

/-- Simultaneously transport all marked points between any two slices.
The maps need not be injective away from the track. -/
theorem spatial (q : Charts.AngularAxis WZ) (K : C(N,WZ)) (_hK : IsEmbedding K)
    (hq : range K ⊆ q.domain) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : C(I, C(N,WZ)), (∀ t, IsEmbedding (f t)) →
      (∀ t, dist (f t) K < δ) → (∀ t, range (f t) ⊆ q.domain) ∧
      ∃ M : C((I × I) × WZ, WZ),
        (∀ t x, M ((t,t),x) = x) ∧
        (∀ t u z, M ((t,u), f t z) = f u z) ∧
        (∀ t u x, dist (M ((t,u),x)) x < 1) ∧
        (∀ t u x, M ((t,u),x) ∈ q.domain → x ∈ q.domain ∧
          dist (q.angle (M ((t,u),x))) (q.angle x) < η) := by
  obtain ⟨s,hs,hq'⟩ := Charts.BallFamily.refine q.isOpen hq
  obtain ⟨ε,hε,hnear⟩ := nearby K s.isOpen hs
  obtain ⟨a,ha,hang⟩ := small_angle q s.compact hq' hη
  obtain ⟨r,hr,hra⟩ := exists_between (lt_min ha zero_lt_one)
  refine ⟨min ε (r/2),lt_min hε (half_pos hr),fun f he hf => ?_⟩
  have inner (t : I) := hnear (f t) (lt_min_iff.mp (hf t)).1
  have bound (t : I) (z : N) : dist (f t z) (K z) < r/2 :=
    (ContinuousMap.dist_apply_le_dist z).trans_lt (lt_min_iff.mp (hf t)).2
  have hd (t u : I) (z : N) : dist (f u z) (f t z) ≤ r := by
    linarith [bound t z,bound u z,dist_triangle_right (f u z) (f t z) (K z)]
  obtain ⟨D,hD,h0,hb⟩ := displacement f he s.isOpen inner hr hd
  let M : C((I × I) × WZ,WZ) :=
    ⟨fun y => D y + y.2,D.continuous.add continuous_snd⟩
  refine ⟨fun t => range_subset_iff.mpr (fun z => hq' (s.inside (inner t z))),
    M,fun t x => ?_,fun t u z => ?_,fun t u x => ?_,fun t u x hx => ?_⟩
  · change D ((t,t),x) + x = x
    rw [h0 t t x (Or.inl rfl),zero_add]
  · change D ((t,u),f t z) + f t z = f u z
    rw [hD,sub_add_cancel]
  · change dist (D ((t,u),x) + x) x < 1
    rw [dist_add_self_left]
    exact (hb _).trans_lt (lt_min_iff.mp hra).2
  · by_cases hy : x ∈ s.inner
    · exact ⟨hq' (s.inside hy),hang _ ((hb _).trans_lt (lt_min_iff.mp hra).1) x (s.inside hy)⟩
    · have eq : M ((t,u),x) = x := by
        change D ((t,u),x) + x = x
        rw [h0 t u x (Or.inr hy),zero_add]
      rw [eq] at hx ⊢
      exact ⟨hx,by simpa⟩

end
end WildKnot.ProductTrack
