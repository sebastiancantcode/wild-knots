import Quadrisecants.Columns
import Mathlib.Topology.TietzeExtension

/-!
# Angular projection of a compact arc and its coincidence graph

The center may be an endpoint. The no-four hypothesis bounds the angular
fibers and rules out antipodal hits at double directions. On disjoint compact
parameter sets the coincidences form a compact graph.
-/

noncomputable section
namespace Quadrisecants.Angular

open Set
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f : ℝ → E} {a b c s t u : ℝ} {I J : Set ℝ}

def punctured (a b c : ℝ) : Set ℝ := Icc a b \ {c}

def angular (f : ℝ → E) (p : E) (s : ℝ) : E := Columns.direction (f s - p)

omit [NormedSpace ℝ E] in
theorem radius_pos (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hs : s ∈ punctured a b c) : 0 < ‖f s - f c‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (hi.ne hs.1 hc hs.2))

theorem continuousOn_angular (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hc : c ∈ Icc a b) : ContinuousOn (angular f (f c)) (punctured a b c) := by
  have h : ContinuousOn f (punctured a b c) := hf.mono (fun _ hx => hx.1)
  have hd : ContinuousOn (fun s => f s - f c) (punctured a b c) := h.sub continuousOn_const
  exact (hd.norm.inv₀ (fun _ hs => (radius_pos hi hc hs).ne')).smul hd

theorem norm_angular (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hs : s ∈ punctured a b c) : ‖angular f (f c) s‖ = 1 :=
  (Columns.direction_spec (radius_pos hi hc hs)).1

theorem radial (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hs : s ∈ punctured a b c) :
    ‖f s - f c‖ • angular f (f c) s = f s - f c :=
  (Columns.direction_spec (radius_pos hi hc hs)).2

theorem radii_ne (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hs : s ∈ punctured a b c) (ht : t ∈ punctured a b c) (hne : s ≠ t)
    (he : angular f (f c) s = angular f (f c) t) : ‖f s - f c‖ ≠ ‖f t - f c‖ := by
  intro hr
  have hh := radial hi hc hs
  rw [hr, he, radial hi hc ht] at hh
  exact hi.ne ht.1 hs.1 hne.symm (sub_left_inj.mp hh)

/-- Two distinct hits on a ray leave no room for a third, even on the opposite ray. -/
theorem no_third_on_line (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hk : Local.marked (f '' Icc a b) = ∅)
    (hs : s ∈ punctured a b c) (ht : t ∈ punctured a b c) (hu : u ∈ punctured a b c)
    (hne : s ≠ t) (he : angular f (f c) s = angular f (f c) t)
    {r : ℝ} (hr : r • angular f (f c) s = f u - f c) : u = s ∨ u = t := by
  by_contra! h
  apply Columns.no_four hk {f s, f t, f u, f c}
  · simp only [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_image_of_mem _ hs.1, mem_image_of_mem _ ht.1,
      mem_image_of_mem _ hu.1, mem_image_of_mem _ hc⟩
  · exact ncard_eq_four.mpr ⟨_, _, _, _, hi.ne hs.1 ht.1 hne, hi.ne hs.1 hu.1 h.1.symm,
      hi.ne hs.1 hc hs.2, hi.ne ht.1 hu.1 h.2.symm, hi.ne ht.1 hc ht.2,
      hi.ne hu.1 hc hu.2, rfl⟩
  · rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨f c, angular f (f c) s, ?_⟩
    intro x hx
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨‖f s - f c‖, by simp [radial hi hc hs]⟩
    · exact ⟨‖f t - f c‖, by simp [he, radial hi hc ht]⟩
    · exact ⟨r, by simp [hr]⟩
    · exact ⟨0, by simp⟩

theorem no_third (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hk : Local.marked (f '' Icc a b) = ∅)
    (hs : s ∈ punctured a b c) (ht : t ∈ punctured a b c) (hu : u ∈ punctured a b c)
    (hne : s ≠ t) (he : angular f (f c) s = angular f (f c) t)
    (hu' : angular f (f c) s = angular f (f c) u) : u = s ∨ u = t :=
  no_third_on_line hi hc hk hs ht hu hne he (r := ‖f u - f c‖)
    (by rw [hu', radial hi hc hu])

/-- Extended cardinality counts an infinite fiber as infinity. -/
theorem fiber_encard_le_two (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hk : Local.marked (f '' Icc a b) = ∅) (v : E) :
    {s ∈ punctured a b c | angular f (f c) s = v}.encard ≤ 2 := by
  let F := {s ∈ punctured a b c | angular f (f c) s = v}
  rcases le_or_gt F.encard 1 with h | h
  · exact h.trans one_le_two
  obtain ⟨s, t, hs, ht, hst⟩ := one_lt_encard_iff.mp h
  have hsub : F ⊆ {s, t} := by
    intro u hu
    exact no_third hi hc hk hs.1 ht.1 hu.1 hst (hs.2.trans ht.2.symm) (hs.2.trans hu.2.symm)
  exact (encard_mono hsub).trans_eq (encard_pair hst)

theorem no_opposite (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hk : Local.marked (f '' Icc a b) = ∅)
    (hs : s ∈ punctured a b c) (ht : t ∈ punctured a b c) (hne : s ≠ t)
    (he : angular f (f c) s = angular f (f c) t) (hu : u ∈ punctured a b c) :
    angular f (f c) u ≠ -angular f (f c) s := by
  intro h
  have hr : (-‖f u - f c‖) • angular f (f c) s = f u - f c := by
    rw [neg_smul, ← smul_neg, ← h, radial hi hc hu]
  have hu' : angular f (f c) u = angular f (f c) s := by
    rcases no_third_on_line hi hc hk hs ht hu hne he hr with rfl | rfl
    · rfl
    · exact he.symm
  have hz : angular f (f c) s ≠ 0 := norm_pos_iff.mp (by rw [norm_angular hi hc hs]; exact zero_lt_one)
  apply (neg_one_lt_zero.trans zero_lt_one : (-1 : ℝ) < 1).ne
  exact smul_left_injective ℝ hz (by simpa only [neg_one_smul, one_smul] using h.symm.trans hu')

/-! ## Remote coincidences -/

/-- Coincidence set in a parameter rectangle, before choosing radial order. -/
def zeros (f : ℝ → E) (p : E) (I J : Set ℝ) : Set (ℝ × ℝ) :=
  {x ∈ I ×ˢ J | angular f p x.1 = angular f p x.2}

theorem compact_zeros (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hc : c ∈ Icc a b) (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c)
    (ki : IsCompact I) (kj : IsCompact J) :
    IsCompact (zeros f (f c) I J) := by
  have hd := continuousOn_angular hf hi hc
  have k := ki.prod kj
  exact k.of_isClosed_subset (k.isClosed.isClosed_eq
    (hd.comp continuousOn_fst (fun _ hx => hI hx.1))
    (hd.comp continuousOn_snd (fun _ hx => hJ hx.2))) (fun _ hx => hx.1)

theorem injective_projections (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hk : Local.marked (f '' Icc a b) = ∅)
    (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c) (hd : Disjoint I J) :
    InjOn Prod.fst (zeros f (f c) I J) ∧ InjOn Prod.snd (zeros f (f c) I J) := by
  have ne {i j} (hi' : i ∈ I) (hj' : j ∈ J) : i ≠ j :=
    fun eq => hd.notMem_of_mem_left hi' (eq.symm ▸ hj')
  constructor
  · rintro ⟨i,j⟩ ⟨⟨hi',hj'⟩, e⟩ ⟨k,l⟩ ⟨⟨_,hl⟩, e'⟩ (he : i = k)
    subst k
    have h := no_third hi hc hk (hI hi') (hJ hj') (hJ hl) (ne hi' hj') e e'
    exact Prod.ext rfl (h.resolve_left (ne hi' hl).symm).symm
  · rintro ⟨i,j⟩ ⟨⟨hi',hj'⟩, e⟩ ⟨k,l⟩ ⟨⟨hk',_⟩, e'⟩ (he : j = l)
    subst l
    have h := no_third hi hc hk (hJ hj') (hI hi') (hI hk') (ne hi' hj').symm e.symm e'.symm
    exact Prod.ext (h.resolve_left (ne hk' hj')).symm rfl

/-- The strict radial order used for the two original hits of the secant family. -/
def orderedZeros (f : ℝ → E) (p : E) (I J : Set ℝ) : Set (ℝ × ℝ) :=
  {x ∈ zeros f p I J | ‖f x.2 - p‖ < ‖f x.1 - p‖}

theorem compact_orderedZeros (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hc : c ∈ Icc a b) (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c)
    (hd : Disjoint I J) (ki : IsCompact I) (kj : IsCompact J) :
    IsCompact (orderedZeros f (f c) I J) := by
  have k := compact_zeros hf hi hc hI hJ ki kj
  have he : orderedZeros f (f c) I J =
      {x ∈ zeros f (f c) I J | ‖f x.2 - f c‖ ≤ ‖f x.1 - f c‖} := by
    ext x
    refine ⟨fun h => ⟨h.1,h.2.le⟩, fun h => ⟨h.1,h.2.lt_of_ne ?_⟩⟩
    have hne : x.1 ≠ x.2 := fun e => hd.notMem_of_mem_left h.1.1.1 (e.symm ▸ h.1.1.2)
    exact (radii_ne hi hc (hI h.1.1.1) (hJ h.1.1.2) hne h.1.2).symm
  have r : ContinuousOn (fun t => ‖f t - f c‖) (Icc a b) := (hf.sub continuousOn_const).norm
  rw [he]
  exact k.of_isClosed_subset (k.isClosed.isClosed_le
    (r.comp continuousOn_snd (fun _ hx => (hJ hx.1.2).1))
    (r.comp continuousOn_fst (fun _ hx => (hI hx.1.1).1))) (fun _ hx => hx.1)

/-- Any compact class of coincidences is the graph of a continuous function
on a closed subset of the parameter line. The function extends to all of ℝ. -/
theorem graph_of_compact (hi : InjOn f (Icc a b)) (hc : c ∈ Icc a b)
    (hk : Local.marked (f '' Icc a b) = ∅)
    (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c) (hd : Disjoint I J)
    {Z : Set (ℝ × ℝ)} (k : IsCompact Z) (hz : Z ⊆ zeros f (f c) I J) :
    ∃ D : Set ℝ, IsCompact D ∧ ∃ g : ℝ → ℝ, Continuous g ∧ Z = (fun x => (x,g x)) '' D := by
  have inj := (injective_projections hi hc hk hI hJ hd).1.mono hz
  obtain ⟨D,hD,g,hg,he⟩ := Secant.compact_graph k (fun i z w hz' hw =>
    congrArg Prod.snd (inj hz' hw rfl))
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq hD ⟨g,hg⟩
  have hg' (x : D) : G x = g x := congrArg (fun m : C(D,ℝ) => m x) hG
  have hp : D = Prod.fst '' Z := by rw [he]; ext x; simp
  refine ⟨D, hp.symm ▸ k.image continuous_fst, G, G.continuous, ?_⟩
  rw [he]
  ext v
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i, i.property, Prod.ext rfl (hg' i)⟩
  · rintro ⟨i,hi',rfl⟩
    exact ⟨⟨i,hi'⟩, Prod.ext rfl (hg' ⟨i,hi'⟩).symm⟩

/-- Explicit ambient shear of the entire ordered zero class onto a compact
subset of the horizontal axis. -/
theorem straighten_orderedZeros (hf : ContinuousOn f (Icc a b)) (hi : InjOn f (Icc a b))
    (hc : c ∈ Icc a b) (hk : Local.marked (f '' Icc a b) = ∅)
    (hI : I ⊆ punctured a b c) (hJ : J ⊆ punctured a b c)
    (hd : Disjoint I J) (ki : IsCompact I) (kj : IsCompact J) :
    ∃ H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), (∀ x, (H x).1 = x.1) ∧
      ∃ D : Set ℝ, IsCompact D ∧ H '' orderedZeros f (f c) I J = D ×ˢ {0} := by
  have k := compact_orderedZeros hf hi hc hI hJ hd ki kj
  obtain ⟨D,hD,g,hg,he⟩ := graph_of_compact hi hc hk hI hJ hd k (fun _ hx => hx.1)
  let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := fun x => (x.1, x.2 - g x.1)
      invFun := fun x => (x.1, x.2 + g x.1)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))
      continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst)) }
  refine ⟨H, fun _ => rfl, D, hD, ?_⟩
  rw [he, image_image]
  ext ⟨x,y⟩
  simp [H, eq_comm]

end Quadrisecants.Angular
