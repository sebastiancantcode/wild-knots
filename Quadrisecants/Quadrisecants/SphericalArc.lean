import Quadrisecants.SpherePlane
import Quadrisecants.Approach

/-! A single planar chart around a spherical fold and short portions of
both incoming paths. -/

namespace Quadrisecants.Slit

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {h : ℝ → E} {α l u r β : ℝ}

theorem spherical_arc (hd : Module.finrank ℝ E = 3)
    (hi : Quadrisecants.Approach.Incoming h α l u r β) :
    ∃ (k : ℝ → Metric.sphere (0:E) 1)
      (e : OpenPartialHomeomorph (Metric.sphere (0:E) 1) ℂ),
      e.target = Set.univ ∧ ∃ a ∈ Set.Ico α l, ∃ b ∈ Set.Ioc r β,
        (∀ t ∈ Set.Icc a b, (k t : E) = h t) ∧ Set.MapsTo k (Set.Icc a b) e.source ∧
        ContinuousOn (e ∘ k) (Set.Icc a b) ∧
        ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, ((e ∘ k) x = (e ∘ k) y ↔ h x = h y) := by
  have hlr := hi.lu.trans hi.ur
  have hαβ := (hi.left.trans hlr).trans hi.right
  let p := projIcc α β hαβ.le
  let k := fun t : ℝ => (⟨h (p t), mem_sphere_zero_iff_norm.mpr
    (hi.unit _ (p t).property)⟩ : Metric.sphere (0:E) 1)
  have ck : Continuous k := by
    apply Continuous.subtype_mk
    exact hi.cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun t => (p t).property)
  have val (t) (ht : t ∈ Icc α β) : (k t : E) = h t := by
    change h (projIcc α β hαβ.le t) = h t
    rw [projIcc_of_mem _ ht]
  have eq {x y} (hx : x ∈ Icc α β) (hy : y ∈ Icc α β) : k x = k y ↔ h x = h y := by
    rw [← val x hx, ← val y hy]
    exact Subtype.ext_iff
  have hL : Icc l u ⊆ Icc α β := Icc_subset_Icc hi.left.le (hi.ur.trans hi.right).le
  have hinj : InjOn k (Icc l u) := fun _ hx _ hy he =>
    hi.simple hx hy ((eq (hL hx) (hL hy)).mp he)
  obtain ⟨e,he,hm⟩ := sphere_plane hd hi.lu k ck.continuousOn hinj
  let T := Ioo α β ∩ k ⁻¹' e.source
  have ho : IsOpen T := isOpen_Ioo.inter (e.open_source.preimage ck)
  have hT : Icc l r ⊆ T := by
    intro t ht
    have ht' : t ∈ Ioo α β := ⟨hi.left.trans_le ht.1,ht.2.trans_lt hi.right⟩
    refine ⟨ht',?_⟩
    change k t ∈ e.source
    rcases le_total t u with htu | hut
    · exact hm ⟨ht.1,htu⟩
    have him : h t ∈ h '' Icc l u := hi.image.symm ▸ mem_image_of_mem h ⟨hut,ht.2⟩
    obtain ⟨s,hs,hes⟩ := him
    rw [← (eq (hL hs) (Ioo_subset_Icc_self ht')).mpr hes]
    exact hm hs
  obtain ⟨a,ha,hA⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hT (left_mem_Icc.mpr hlr.le))))
  obtain ⟨b,hb,hB⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds (hT (right_mem_Icc.mpr hlr.le))))
  have sub : Icc a b ⊆ T := by
    rw [← Icc_union_Icc_eq_Icc ha.le (hlr.trans hb).le,
      ← Icc_union_Icc_eq_Icc hlr.le hb.le]
    exact union_subset hA (union_subset hT hB)
  have sub' : Icc a b ⊆ Icc α β := fun _ ht => Ioo_subset_Icc_self (sub ht).1
  have maps : MapsTo k (Icc a b) e.source := fun _ ht => (sub ht).2
  refine ⟨k,e,he,a,⟨(hA (left_mem_Icc.mpr ha.le)).1.1.le,ha⟩,
    b,⟨hb,(hB (right_mem_Icc.mpr hb.le)).1.2.le⟩,fun t ht => val t (sub' ht),
    maps,e.continuousOn.comp ck.continuousOn maps,?_⟩
  intro x hx y hy
  exact (e.injOn.eq_iff (maps hx) (maps hy)).trans (eq (sub' hx) (sub' hy))

end Quadrisecants.Slit
