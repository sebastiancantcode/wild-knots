import Quadrisecants.Matching

/-!
# Noncompact components with both projections relatively compact in the domain

For the ordered coincidence set in §2.6, a component whose projections
stay away from the ends can lose only one point on taking its closure.
This point is the tip of a fold. The closed graph pairs the two closed
intervals in reverse order and the component itself omits the tip.
-/

namespace Quadrisecants.Fold

open Set Quadrisecants.Matching

variable {C : Set (ℝ × ℝ)} {a u b : ℝ}

/-- The matching is compact as soon as either coordinate interval is compact. -/
theorem compact_of_projection (hc : IsPreconnected C) (h₁ : InjOn Prod.fst C)
    (h₂ : InjOn Prod.snd C) (hk : IsCompact (Prod.fst '' C) ∨ IsCompact (Prod.snd '' C)) :
    IsCompact C := by
  obtain ⟨e, _, he⟩ := partner_homeomorph hc h₁ h₂
  have : CompactSpace (Prod.fst '' C) := by
    rcases hk with h | h
    · exact isCompact_iff_compactSpace.mp h
    · have := isCompact_iff_compactSpace.mp h
      exact e.symm.compactSpace
  let g := fun x : Prod.fst '' C => ((x : ℝ), (e x : ℝ))
  have hg : Continuous g :=
    continuous_subtype_val.prodMk (continuous_subtype_val.comp e.continuous)
  have hr : range g = C := by
    refine Subset.antisymm (range_subset_iff.mpr he) ?_
    intro p hp
    let s : Prod.fst '' C := ⟨p.1, mem_image_of_mem _ hp⟩
    exact ⟨s, h₁ (he s) hp rfl⟩
  rw [← hr]
  exact isCompact_range hg

/-- Order separation persists weakly on both closed projections. -/
theorem ordered_closure (hc : IsPreconnected C) (hlt : ∀ x ∈ C, x.1 < x.2)
    (hd : Disjoint (Prod.fst '' C) (Prod.snd '' C)) :
    ∀ x ∈ closure C, ∀ y ∈ closure C, x.1 ≤ y.2 := by
  have hsep (x) (hx : x ∈ C) (y) (hy : y ∈ C) : x.1 < y.2 := by
    by_contra! h
    exact hd.notMem_of_mem_right (mem_image_of_mem _ hy)
      ((projections hc).1.out (mem_image_of_mem _ hy) (mem_image_of_mem _ hx)
        ⟨(hlt y hy).le, h⟩)
  intro x hx y hy
  refine le_on_closure (f := Prod.fst) (g := fun _ => y.2) ?_
    continuous_fst.continuousOn continuousOn_const hx
  intro z hz
  exact le_on_closure (f := fun _ => z.1) (g := Prod.snd) (fun w hw => (hsep z hz w hw).le)
    continuousOn_const continuous_snd.continuousOn hy

/-- All missing points are diagonal, hence equal by order separation.
Neither coordinate can already use the tip, since that projection would
then be compact. -/
theorem unique_tip (hc : IsPreconnected C) (h₁ : InjOn Prod.fst C) (h₂ : InjOn Prod.snd C)
    (hd : Disjoint (Prod.fst '' C) (Prod.snd '' C)) (hlt : ∀ x ∈ C, x.1 < x.2)
    (hk : IsCompact (closure C)) (hn : ¬ IsCompact C)
    (hlim : ∀ x ∈ closure C, x.1 ≠ x.2 → x ∈ C) :
    ∃ u : ℝ, closure C = insert (u, u) C ∧ u ∉ Prod.fst '' C ∧ u ∉ Prod.snd '' C ∧
      ∀ p ∈ C, p.1 < u ∧ u < p.2 := by
  have hnsub : ¬ closure C ⊆ C := fun h => hn ((Subset.antisymm h subset_closure) ▸ hk)
  obtain ⟨⟨u, v⟩, hu, hnot⟩ := not_subset.mp hnsub
  have huv : u = v := by_contra fun h => hnot (hlim _ hu h)
  subst v
  have hsep := ordered_closure hc hlt hd
  have he : closure C = insert (u, u) C := by
    refine Subset.antisymm ?_ (insert_subset hu subset_closure)
    intro p hp
    by_cases h : p.1 = p.2
    · have h₀ : p.1 = u := le_antisymm (hsep p hp _ hu) (h.symm ▸ hsep _ hu p hp)
      exact .inl (Prod.ext h₀ (h.symm.trans h₀))
    · exact .inr (hlim _ hp h)
  have hleft : u ∉ Prod.fst '' C := by
    intro h
    apply hn
    apply compact_of_projection hc h₁ h₂
    left
    have h' := hk.image continuous_fst
    rwa [he, image_insert_eq, insert_eq_of_mem h] at h'
  have hright : u ∉ Prod.snd '' C := by
    intro h
    apply hn
    apply compact_of_projection hc h₁ h₂
    right
    have h' := hk.image continuous_snd
    rwa [he, image_insert_eq, insert_eq_of_mem h] at h'
  refine ⟨u, he, hleft, hright, ?_⟩
  intro p hp
  exact ⟨(hsep p (subset_closure hp) _ hu).lt_of_ne (fun h => hleft ⟨p, hp, h⟩),
    (hsep _ hu p (subset_closure hp)).lt_of_ne (fun h => hright ⟨p, hp, h.symm⟩)⟩

/-- One reversed pair of comparisons determines the orientation everywhere. -/
theorem reversed (hc : IsPreconnected C) (h₁ : InjOn Prod.fst C) (h₂ : InjOn Prod.snd C)
    {p q : ℝ × ℝ} (hp : p ∈ C) (hq : q ∈ C) (hl : p.1 < q.1) (hr : q.2 < p.2) :
    ∀ x ∈ C, ∀ y ∈ C, x.1 ≤ y.1 → y.2 ≤ x.2 := by
  obtain ⟨e, hm, he⟩ := partner_homeomorph hc h₁ h₂
  have eval (x) (hx : x ∈ C) :
      (e ⟨x.1, mem_image_of_mem _ hx⟩ : ℝ) = x.2 :=
    congrArg Prod.snd (h₁ (he ⟨x.1, mem_image_of_mem _ hx⟩) hx rfl)
  rcases hm with h | h
  · exfalso
    apply hr.not_ge
    rw [← eval p hp, ← eval q hq]
    exact h.monotone (show (⟨p.1, mem_image_of_mem _ hp⟩ : Prod.fst '' C) ≤
      ⟨q.1, mem_image_of_mem _ hq⟩ from hl.le)
  · intro x hx y hy hxy
    rw [← eval x hx, ← eval y hy]
    exact h.antitone (show (⟨x.1, mem_image_of_mem _ hx⟩ : Prod.fst '' C) ≤
      ⟨y.1, mem_image_of_mem _ hy⟩ from hxy)

/-- The geometric data of a fold, with both outer endpoints included. -/
structure IsFold (C : Set (ℝ × ℝ)) (a u b : ℝ) : Prop where
  left_lt : a < u
  right_lt : u < b
  base : (a, b) ∈ C
  fst_image : Prod.fst '' C = Ico a u
  snd_image : Prod.snd '' C = Ioc u b
  closure_eq : closure C = insert (u, u) C
  fst_closed : Prod.fst '' closure C = Icc a u
  snd_closed : Prod.snd '' closure C = Icc u b
  connected : IsPreconnected C
  inj_fst : InjOn Prod.fst (closure C)
  inj_snd : InjOn Prod.snd (closure C)
  order_rev : ∀ x ∈ closure C, ∀ y ∈ closure C, x.1 ≤ y.1 → y.2 ≤ x.2

/-- The missing diagonal point completes the graph. Minimize the first
coordinate on the completed graph to find both outer endpoints at once. -/
theorem fold_of_diagonal_limits (hc : IsConnected C) (h₁ : InjOn Prod.fst C)
    (h₂ : InjOn Prod.snd C) (hd : Disjoint (Prod.fst '' C) (Prod.snd '' C))
    (hlt : ∀ x ∈ C, x.1 < x.2) (hk : IsCompact (closure C)) (hn : ¬ IsCompact C)
    (hlim : ∀ x ∈ closure C, x.1 ≠ x.2 → x ∈ C) :
    ∃ a u b, IsFold C a u b := by
  obtain ⟨u, he, hu₁, hu₂, hcross⟩ := unique_tip hc.2 h₁ h₂ hd hlt hk hn hlim
  have hu : (u, u) ∈ closure C := he.symm ▸ mem_insert _ _
  have hu' : (u, u) ∉ C := fun h => hu₁ (mem_image_of_mem _ h)
  have hi₁ : InjOn Prod.fst (closure C) := by
    rw [he]
    exact (injOn_insert hu').mpr ⟨h₁, hu₁⟩
  have hi₂ : InjOn Prod.snd (closure C) := by
    rw [he]
    exact (injOn_insert hu').mpr ⟨h₂, hu₂⟩
  obtain ⟨p, hp⟩ := hc.nonempty
  have hrev := reversed hc.2.closure hi₁ hi₂ (subset_closure hp) hu
    (hcross p hp).1 (hcross p hp).2
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := hk.exists_isMinOn ⟨_, hu⟩ continuous_fst.continuousOn
  have ha : a < u := lt_of_le_of_lt (hmin (subset_closure hp)) (hcross p hp).1
  have hab' : (a, b) ∈ C := by
    rw [he] at hab
    exact hab.resolve_left (fun h => ha.ne (congrArg Prod.fst h))
  have hb : u < b := (hcross _ hab').2
  have hsep := ordered_closure hc.2 hlt hd
  obtain ⟨hL, hR⟩ := projections hc.2.closure
  have hleft : Prod.fst '' closure C = Icc a u := by
    refine Subset.antisymm ?_ (hL.out (mem_image_of_mem _ hab) (mem_image_of_mem _ hu))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hmin hx, hsep x hx _ hu⟩
  have hright : Prod.snd '' closure C = Icc u b := by
    refine Subset.antisymm ?_ (hR.out (mem_image_of_mem _ hu) (mem_image_of_mem _ hab))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hsep _ hu x hx, hrev _ hab x hx (hmin hx)⟩
  refine ⟨a, u, b, ha, hb, hab', ?_, ?_, he, hleft, hright, hc.2, hi₁, hi₂, hrev⟩
  · rw [← Icc_sdiff_right, ← hleft, he, image_insert_eq]
    ext x
    by_cases h : x = u <;> simp [h, hu₁]
  · rw [← Icc_sdiff_left, ← hright, he, image_insert_eq]
    ext x
    by_cases h : x = u <;> simp [h, hu₂]

private theorem IsFold.graph {D : Set (ℝ × ℝ)} {I J : Set ℝ} (hf : IsFold C a u b)
    (hc : IsPreconnected D) (hs : D ⊆ closure C)
    (hI : Prod.fst '' D = I) (hJ : Prod.snd '' D = J) :
    ∃ e : I ≃ₜ J, StrictAnti e ∧ ∀ x : I, ((x : ℝ), (e x : ℝ)) ∈ D := by
  subst I J
  obtain ⟨e, _, he⟩ := partner_homeomorph hc (hf.inj_fst.mono hs) (hf.inj_snd.mono hs)
  refine ⟨e, ?_, he⟩
  intro x y hxy
  exact lt_of_le_of_ne (hf.order_rev _ (hs (he x)) _ (hs (he y)) hxy.le)
    (fun h => hxy.ne (e.injective h.symm))

/-- The original component pairs the two half-open intervals. -/
theorem IsFold.homeomorph (hf : IsFold C a u b) :
    ∃ e : Ico a u ≃ₜ Ioc u b, StrictAnti e ∧
      ∀ x : Ico a u, ((x : ℝ), (e x : ℝ)) ∈ C :=
  hf.graph hf.connected subset_closure hf.fst_image hf.snd_image

/-- Adjoining the tip extends the partner continuously to both closed sides. -/
theorem IsFold.closed_homeomorph (hf : IsFold C a u b) :
    ∃ e : Icc a u ≃ₜ Icc u b, StrictAnti e ∧
      ∀ x : Icc a u, ((x : ℝ), (e x : ℝ)) ∈ closure C :=
  hf.graph hf.connected.closure Subset.rfl hf.fst_closed hf.snd_closed

section Coincidences

variable {Y : Type*} {h : ℝ → Y} {T : Set ℝ} {p : ℝ × ℝ}

/-- Classification for components compactly contained in the parameter
domain in both coordinates, after the compact components have been removed. -/
theorem classify [TopologicalSpace Y] [T2Space Y] (hh : ContinuousOn h T)
    (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hC : C = connectedComponentIn (pairs h T) p) (hn : ¬ IsCompact C)
    (k₁ : IsCompact (closure (Prod.fst '' C))) (k₂ : IsCompact (closure (Prod.snd '' C)))
    (t₁ : closure (Prod.fst '' C) ⊆ T) (t₂ : closure (Prod.snd '' C) ⊆ T) :
    ∃ a u b, IsFold C a u b ∧ Icc a b ⊆ T ∧ h a = h b := by
  have hne : C.Nonempty := nonempty_iff_ne_empty.mpr (fun he => hn (he ▸ isCompact_empty))
  have hp : p ∈ pairs h T := connectedComponentIn_nonempty_iff.mp (hC ▸ hne)
  have hc : IsConnected C := hC.symm ▸ isConnected_connectedComponentIn_iff.mpr hp
  have hs : C ⊆ pairs h T := hC.symm ▸ connectedComponentIn_subset _ _
  have hprod : closure C ⊆ closure (Prod.fst '' C) ×ˢ closure (Prod.snd '' C) :=
    closure_minimal (fun _ hx =>
      ⟨subset_closure (mem_image_of_mem _ hx), subset_closure (mem_image_of_mem _ hx)⟩)
      (k₁.prod k₂).isClosed
  have hk := (k₁.prod k₂).of_isClosed_subset isClosed_closure hprod
  have ht : closure C ⊆ T ×ˢ T := fun _ hx => ⟨t₁ (hprod hx).1, t₂ (hprod hx).2⟩
  have hlim (x) (hx : x ∈ closure C) (hne' : x.1 ≠ x.2) : x ∈ C := by
    rw [hC]
    exact limit_mem_component hh hp (hC ▸ hx) (ht hx) hne'
  obtain ⟨h₁, h₂, hd⟩ := pair_projections htwo hs
  obtain ⟨a, u, b, hf⟩ := fold_of_diagonal_limits hc h₁ h₂ hd (fun _ hx => (hs hx).2.1)
    hk hn hlim
  refine ⟨a, u, b, hf, ?_, (hs hf.base).2.2⟩
  rw [← Icc_union_Icc_eq_Icc hf.left_lt.le hf.right_lt.le, ← hf.fst_closed, ← hf.snd_closed]
  exact union_subset (image_subset_iff.mpr (fun _ hx => (ht hx).1))
    (image_subset_iff.mpr (fun _ hx => (ht hx).2))

/-- Each closed side traces the same simple arc. In particular the tip is
visited just once on this fold. -/
theorem IsFold.simple_arc (hf : IsFold C a u b) (hs : C ⊆ pairs h T) (hu : u ∈ T)
    (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2) :
    InjOn h (Icc a u) ∧ InjOn h (Icc u b) ∧ h '' Icc a u = h '' Icc u b := by
  have hleft : InjOn h (Prod.fst '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact congrArg Prod.fst (unique_pair htwo (hs hx) (hs hy) he)
  have hright : InjOn h (Prod.snd '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact congrArg Prod.snd (unique_pair htwo (hs hx) (hs hy)
      ((hs hx).2.2.trans (he.trans (hs hy).2.2.symm)))
  have him : h '' (Prod.fst '' C) = h '' (Prod.snd '' C) := by
    rw [image_image, image_image]
    exact image_congr (fun _ hx => (hs hx).2.2)
  have unique : h u ∉ h '' (Prod.fst '' C) := by
    rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
    have hx₁ : x.1 ∈ Ico a u := hf.fst_image ▸ mem_image_of_mem _ hx
    have hx₂ : x.2 ∈ Ioc u b := hf.snd_image ▸ mem_image_of_mem _ hx
    have hp : (x.1, u) ∈ pairs h T := ⟨⟨(hs hx).1.1, hu⟩, hx₁.2, he⟩
    exact hx₂.1.ne (congrArg Prod.snd (unique_pair htwo hp (hs hx) rfl))
  rw [hf.fst_image, hf.snd_image] at him
  rw [hf.fst_image] at hleft unique
  rw [hf.snd_image] at hright
  rw [← insert_right_Ico hf.left_lt.le, ← insert_left_Ioc hf.right_lt.le,
    injOn_insert (show u ∉ Ico a u from fun h => lt_irrefl _ h.2),
    injOn_insert (show u ∉ Ioc u b from fun h => lt_irrefl _ h.1),
    image_insert_eq, image_insert_eq, ← him]
  exact ⟨⟨hleft, unique⟩, ⟨hright, unique⟩, rfl⟩

variable {D : Set (ℝ × ℝ)} {c v d : ℝ}

private theorem IsFold.right_of (hf : IsFold C a u b) (hg : IsFold D c v d)
    (hs : C ⊆ pairs h T) (ht : D ⊆ pairs h T) (hcd : Disjoint C D)
    (htwo : ∀ w, {s ∈ T | h s = w}.encard ≤ 2) (hac : a ≤ c) : b < c := by
  obtain ⟨hi, _, hdis⟩ := pair_projections htwo (Subset.rfl : pairs h T ⊆ pairs h T)
  have hsep : Disjoint (Ioc u b) (Ico c v) := by
    rw [← hf.snd_image, ← hg.fst_image]
    exact hdis.symm.mono (image_mono hs) (image_mono ht)
  by_contra! hcb
  rcases lt_trichotomy c u with hcu | hcu | huc
  · have hm : c ∈ Prod.fst '' C := hf.fst_image.symm ▸ (show c ∈ Ico a u from ⟨hac, hcu⟩)
    obtain ⟨x, hx, he⟩ := hm
    have heq : x = (c, d) := hi (hs hx) (ht hg.base) he
    exact hcd.notMem_of_mem_left hx (heq.symm ▸ hg.base)
  · subst c
    obtain ⟨t, hut, ht'⟩ := exists_between (lt_min hf.right_lt hg.left_lt)
    exact hsep.notMem_of_mem_left ⟨hut, (lt_min_iff.mp ht').1.le⟩
      ⟨hut.le, (lt_min_iff.mp ht').2⟩
  · exact hsep.notMem_of_mem_left ⟨huc, hcb⟩ ⟨le_rfl, hg.left_lt⟩

/-- Even the closed intervals of disjoint folds are disjoint. The case
where a base endpoint equals the other tip uses a nearby interior point. -/
theorem IsFold.disjoint (hf : IsFold C a u b) (hg : IsFold D c v d)
    (hs : C ⊆ pairs h T) (ht : D ⊆ pairs h T) (hcd : Disjoint C D)
    (htwo : ∀ w, {s ∈ T | h s = w}.encard ≤ 2) :
    Disjoint (Icc a b) (Icc c d) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases le_total a c with hac | hca
  · exact (hf.right_of hg hs ht hcd htwo hac).not_ge (hy.1.trans hx.2)
  · exact (hg.right_of hf ht hs hcd.symm htwo hca).not_ge (hx.1.trans hy.2)

end Coincidences

end Quadrisecants.Fold
