import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-!
# Disjoint rectangles around compact subsets of a straightened axis

For the covers in §§2.4 and 3, it suffices that each closed interval
contained in the contact set fits inside a member of the cover. Pairs
of endpoints that cannot fit form a compact set. Every such pair is
separated by a cut off the contact set, so finitely many cuts suffice.
The tube lemma then gives a common vertical thickness.
-/

namespace Quadrisecants.Rectangles

open Set Filter Metric
open scoped Topology

variable {ι : Type*} {K : Set ℝ}

/-- Extend a closed horizontal interval a little at both ends. -/
private lemma extend_interval {a b : ℝ} {V : Set ℝ}
    (hab : a ≤ b) (hV : IsOpen V) (h : Icc a b ⊆ V) :
    ∃ l r, l < a ∧ b < r ∧ Icc l r ⊆ V := by
  obtain ⟨l, _, _, hl, hL⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hV.mem_nhds (h (left_mem_Icc.mpr hab)))
  obtain ⟨_, r, _, hr, hR⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hV.mem_nhds (h (right_mem_Icc.mpr hab)))
  have hl' := Icc_mem_nhds_iff.mp hl
  have hr' := Icc_mem_nhds_iff.mp hr
  refine ⟨l, r, hl'.1, hr'.2, ?_⟩
  rw [← Icc_union_Icc_eq_Icc (hl'.1.le.trans hab) hr'.2.le,
    ← Icc_union_Icc_eq_Icc hl'.1.le hab]
  exact union_subset (union_subset ((Icc_subset_Icc le_rfl hl'.2.le).trans hL) h)
    ((Icc_subset_Icc hr'.1.le le_rfl).trans hR)

private lemma finite_cuts (hK : IsCompact K) {V : ι → Set ℝ}
    (hV : ∀ i, IsOpen (V i))
    (hfit : ∀ a b, a ≤ b → Icc a b ⊆ K → ∃ i, Icc a b ⊆ V i) :
    ∃ S : Set ℝ, S.Finite ∧ S ⊆ Kᶜ ∧
      ∀ a ∈ K, ∀ b ∈ K, a ≤ b → (∀ c ∈ S, c ∉ Ioo a b) → ∃ i, Icc a b ⊆ V i := by
  let good : Set (ℝ × ℝ) :=
    {p | ∃ i l r, l < p.1 ∧ p.2 < r ∧ Icc l r ⊆ V i}
  have hgood : IsOpen good := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro p ⟨i, l, r, hl, hr, h⟩
    exact ⟨Ioi l ×ˢ Iio r, fun q hq => ⟨i, l, r, hq.1, hq.2, h⟩,
      isOpen_Ioi.prod isOpen_Iio, hl, hr⟩
  let bad := ((K ×ˢ K) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) ∩ goodᶜ
  have hc : IsCompact bad :=
    ((hK.prod hK).inter_right (isClosed_le continuous_fst continuous_snd)).inter_right
      hgood.isClosed_compl
  have hsep : bad ⊆ ⋃ c ∈ Kᶜ, Iio c ×ˢ Ioi c := by
    rintro ⟨a,b⟩ ⟨⟨⟨ha,hb⟩,hab⟩,hbad⟩
    have hn : ¬ Icc a b ⊆ K := by
      intro hs
      obtain ⟨i,hi⟩ := hfit a b hab hs
      obtain ⟨l,r,hl,hr,h⟩ := extend_interval hab (hV i) hi
      exact hbad ⟨i,l,r,hl,hr,h⟩
    obtain ⟨c, h, hc⟩ := not_subset.mp hn
    exact mem_iUnion₂.mpr ⟨c,hc,lt_of_le_of_ne h.1 (fun e => hc (e ▸ ha)),
      lt_of_le_of_ne h.2 (fun e => hc (e.symm ▸ hb))⟩
  obtain ⟨S, hS, hf, hsep'⟩ := hc.elim_finite_subcover_image
    (fun _ _ => isOpen_Iio.prod isOpen_Ioi) hsep
  refine ⟨S,hf,hS,?_⟩
  intro a ha b hb hab hcut
  have hg : (a,b) ∈ good := by
    by_contra hn
    obtain ⟨c,hc,hl,hr⟩ := mem_iUnion₂.mp (hsep' (show (a,b) ∈ bad from
      ⟨⟨⟨ha,hb⟩,hab⟩,hn⟩))
    exact hcut c hc ⟨hl,hr⟩
  obtain ⟨i,l,r,hl,hr,h⟩ := hg
  exact ⟨i,(Icc_subset_Icc hl.le hr.le).trans h⟩

/-- Split at cuts outside the set. Both recursive calls use open half-lines so even
the closed intervals from opposite sides of the cut are disjoint. -/
private lemma cover_from_cuts {S : Set ℝ} (hf : S.Finite) (hK : IsCompact K)
    (hS : S ⊆ Kᶜ) {V : ι → Set ℝ} (hV : ∀ i, IsOpen (V i))
    (hfit : ∀ a ∈ K, ∀ b ∈ K, a ≤ b → (∀ c ∈ S, c ∉ Ioo a b) → ∃ i, Icc a b ⊆ V i) :
    ∃ F : Set (ℝ × ℝ), F.Finite ∧ F.PairwiseDisjoint (fun p => Icc p.1 p.2) ∧
      (∀ x ∈ K, ∃ p ∈ F, x ∈ Ioo p.1 p.2) ∧
      (∀ p ∈ F, (∃ x ∈ K, x ∈ Ioo p.1 p.2) ∧ ∃ i, Icc p.1 p.2 ⊆ V i) := by
  induction S, hf using Set.Finite.induction_on generalizing K V with
  | empty =>
    rcases K.eq_empty_or_nonempty with h | h
    · subst K
      exact ⟨∅,finite_empty,pairwiseDisjoint_empty,by simp,by simp⟩
    obtain ⟨a,ha⟩ := hK.exists_isLeast h
    obtain ⟨b,hb⟩ := hK.exists_isGreatest h
    have hab := ha.2 hb.1
    obtain ⟨i,hi⟩ := hfit a ha.1 b hb.1 hab (by simp)
    obtain ⟨l,r,hl,hr,hsub⟩ := extend_interval hab (hV i) hi
    refine ⟨{(l,r)}, finite_singleton _, pairwiseDisjoint_singleton _ _, ?_, ?_⟩
    · exact fun x hx => ⟨(l,r),rfl,hl.trans_le (ha.2 hx),(hb.2 hx).trans_lt hr⟩
    · rintro p (rfl : p = (l,r))
      exact ⟨⟨a,ha.1,hl,hab.trans_lt hr⟩,i,hsub⟩
  | @insert c S _ _ ih =>
    have hc : c ∉ K := hS (mem_insert _ _)
    have hS' : S ⊆ Kᶜ := (subset_insert _ _).trans hS
    have hL (x : ℝ) (hx : x ∈ K ∩ Iic c) : x < c :=
      lt_of_le_of_ne hx.2 (fun e => hc (e ▸ hx.1))
    have hR (x : ℝ) (hx : x ∈ K ∩ Ici c) : c < x :=
      lt_of_le_of_ne hx.2 (fun e => hc (e.symm ▸ hx.1))
    obtain ⟨L,fl,dl,cl,sl⟩ := ih (hK.inter_right (isClosed_Iic (a := c)))
      (fun _ h hh => hS' h hh.1) (fun i => (hV i).inter (isOpen_Iio (a := c))) (by
        intro a ha b hb hab hcut
        obtain ⟨i,hi⟩ := hfit a ha.1 b hb.1 hab (by
          rintro t (rfl | ht)
          · exact fun ht => (hL b hb).asymm ht.2
          · exact hcut t ht)
        exact ⟨i,fun _ hx => ⟨hi hx,hx.2.trans_lt (hL b hb)⟩⟩)
    obtain ⟨R,fr,dr,cr,sr⟩ := ih (hK.inter_right (isClosed_Ici (a := c)))
      (fun _ h hh => hS' h hh.1) (fun i => (hV i).inter (isOpen_Ioi (a := c))) (by
        intro a ha b hb hab hcut
        obtain ⟨i,hi⟩ := hfit a ha.1 b hb.1 hab (by
          rintro t (rfl | ht)
          · exact fun ht => (hR a ha).asymm ht.1
          · exact hcut t ht)
        exact ⟨i,fun _ hx => ⟨hi hx,(hR a ha).trans_le hx.1⟩⟩)
    refine ⟨L ∪ R,fl.union fr,dl.union dr ?_,?_,?_⟩
    · intro p hp q hq _
      obtain ⟨_,hl⟩ := (sl p hp).2
      obtain ⟨_,hr⟩ := (sr q hq).2
      exact disjoint_left.mpr fun x h₁ h₂ => lt_asymm (show x < c from (hl h₁).2) (hr h₂).2
    · intro x hx
      rcases le_total x c with h | h
      · obtain ⟨p,hp,hx'⟩ := cl x ⟨hx,h⟩
        exact ⟨p,Or.inl hp,hx'⟩
      · obtain ⟨p,hp,hx'⟩ := cr x ⟨hx,h⟩
        exact ⟨p,Or.inr hp,hx'⟩
    · rintro p (hp | hp)
      · obtain ⟨⟨x,hx,h⟩,i,hi⟩ := sl p hp
        exact ⟨⟨x,hx.1,h⟩,i,hi.trans inter_subset_left⟩
      · obtain ⟨⟨x,hx,h⟩,i,hi⟩ := sr p hp
        exact ⟨⟨x,hx.1,h⟩,i,hi.trans inter_subset_left⟩

/-- Closed rectangle with horizontal endpoints `p.1`, `p.2` and vertical half-height `t`. -/
def rect (t : ℝ) (p : ℝ × ℝ) : Set (ℝ × ℝ) := Icc p.1 p.2 ×ˢ Icc (-t) t

lemma rect_compact (t : ℝ) (p : ℝ × ℝ) : IsCompact (rect t p) :=
  isCompact_Icc.prod isCompact_Icc

lemma rect_closed (t : ℝ) (p : ℝ × ℝ) : IsClosed (rect t p) :=
  (rect_compact t p).isClosed

lemma interior_rect (t : ℝ) (p : ℝ × ℝ) :
    interior (rect t p) = Ioo p.1 p.2 ×ˢ Ioo (-t) t := by
  rw [rect,interior_prod_eq,interior_Icc,interior_Icc]

/-- A finite disjoint cover by genuine rectangles. Each rectangle meets
the compact set in its interior, with no unused rectangles. -/
structure RectCover (K : Set ℝ) (t : ℝ) (F : Set (ℝ × ℝ)) : Prop where
  pos : 0 < t
  finite : F.Finite
  disjoint : F.PairwiseDisjoint (rect t)
  covers : ∀ x ∈ K, ∃ p ∈ F, (x, (0 : ℝ)) ∈ interior (rect t p)
  hits : ∀ p ∈ F, ∃ x ∈ K, (x, (0 : ℝ)) ∈ interior (rect t p)

variable {F : Set (ℝ × ℝ)} {t ε : ℝ} {U : ι → Set (ℝ × ℝ)}

lemma RectCover.ordered (h : RectCover K t F) {p : ℝ × ℝ} (hp : p ∈ F) : p.1 < p.2 := by
  obtain ⟨x,_,hx⟩ := h.hits p hp
  rw [interior_rect] at hx
  exact hx.1.1.trans hx.1.2

/-- The cover excludes all contacts from every rectangle boundary. -/
lemma RectCover.avoids_frontier (h : RectCover K t F) {p : ℝ × ℝ} (hp : p ∈ F)
    {x : ℝ} (hx : x ∈ K) : (x, (0 : ℝ)) ∉ frontier (rect t p) := by
  obtain ⟨q,hq,hint⟩ := h.covers x hx
  rw [frontier,(rect_closed t p).closure_eq]
  intro hb
  by_cases e : p = q
  · subst q
    exact hb.2 hint
  exact disjoint_left.mp (h.disjoint hp hq e) hb.1 (interior_subset hint)

/-- If the contact set is connected, it lies in a single rectangle.
No other rectangle occurs because the cover has no unused members. -/
theorem RectCover.singleton_of_connected (h : RectCover K t F) (hc : IsConnected K) :
    ∃ p, F = {p} := by
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨p,hp,hint⟩ := h.covers x hx
  let axis := fun y : ℝ => (y,(0 : ℝ))
  have hconn : IsPreconnected (axis '' K) :=
    hc.isPreconnected.image axis (continuous_id.prodMk continuous_const).continuousOn
  have hall : axis '' K ⊆ interior (rect t p) := by
    refine hconn.subset_of_closure_inter_subset isOpen_interior
      ⟨axis x,⟨x,hx,rfl⟩,hint⟩ ?_
    rintro _ ⟨hl,y,hy,rfl⟩
    by_contra hn
    exact h.avoids_frontier hp hy ⟨closure_mono interior_subset hl,hn⟩
  refine ⟨p,Subset.antisymm ?_ (singleton_subset_iff.mpr hp)⟩
  intro q hq
  apply mem_singleton_iff.mpr
  by_contra hne
  obtain ⟨y,hy,hyq⟩ := h.hits q hq
  exact disjoint_left.mp (h.disjoint hq hp hne) (interior_subset hyq)
    (interior_subset (hall ⟨y,hy,rfl⟩))

private lemma thicken {p : ℝ × ℝ} {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (h : ∀ x ∈ Icc p.1 p.2, (x, (0 : ℝ)) ∈ W) :
    ∀ᶠ r in 𝓝 (0 : ℝ), rect r p ⊆ W := by
  have hsub : Icc p.1 p.2 ×ˢ ({0} : Set ℝ) ⊆ W := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    have e : y = 0 := hy
    exact e.symm ▸ h x hx
  obtain ⟨A,B,_,hB,hA,h0,hAB⟩ := generalized_tube_lemma
    isCompact_Icc isCompact_singleton hW hsub
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hB.mem_nhds (singleton_subset_iff.mp h0))
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with r hr
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt] at hr
  refine (Set.prod_mono hA ?_).trans hAB
  intro y hy
  apply hball
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
  exact ⟨(neg_lt_neg hr.2).trans_le hy.1,hy.2.trans_lt hr.2⟩

/-- A common arbitrarily small half-height suffices. The only condition on
the open family is that each closed interval in `K` fit into one member. -/
theorem exists_subordinate_rectangles (hK : IsCompact K) (hU : ∀ i, IsOpen (U i))
    (hfit : ∀ a b, a ≤ b → Icc a b ⊆ K → ∃ i, ∀ x ∈ Icc a b, (x, (0 : ℝ)) ∈ U i)
    (hε : 0 < ε) :
    ∃ t F, t < ε ∧ RectCover K t F ∧ ∀ p ∈ F, ∃ i, rect t p ⊆ U i := by
  let V := fun i => (fun x : ℝ => (x,(0 : ℝ))) ⁻¹' U i
  have hV : ∀ i, IsOpen (V i) := fun i =>
    (hU i).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨S,hf,hS,hcut⟩ := finite_cuts hK hV
    (fun a b hab h => (hfit a b hab h).imp fun _ h' _ hx => h' _ hx)
  obtain ⟨F,hF,hd,hc,hs⟩ := cover_from_cuts hf hK hS hV hcut
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ p ∈ F, ∃ i, rect t p ⊆ U i := by
    apply hF.eventually_all.mpr
    intro p hp
    obtain ⟨i,hi⟩ := (hs p hp).2
    exact (thicken (p := p) (hU i) (fun _ hx => hi hx)).mono fun _ h => ⟨i,h⟩
  obtain ⟨δ,hδ,hsafe⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hε hδ)
  have hsmall : t ∈ ball (0 : ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht]
    exact (lt_min_iff.mp ht').2
  have hint (p : ℝ × ℝ) (x : ℝ) (hx : x ∈ Ioo p.1 p.2) :
      (x, (0 : ℝ)) ∈ interior (rect t p) := by
    rw [interior_rect]
    exact ⟨hx,neg_lt_zero.mpr ht,ht⟩
  refine ⟨t,F,(lt_min_iff.mp ht').1,⟨ht,hF,?_,?_,?_⟩,hsafe hsmall⟩
  · intro p hp q hq hne
    exact disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hd hp hq hne) hx.1 hy.1
  · intro x hx
    obtain ⟨p,hp,h⟩ := hc x hx
    exact ⟨p,hp,hint p x h⟩
  · intro p hp
    obtain ⟨x,hx,h⟩ := (hs p hp).1
    exact ⟨x,hx,hint p x h⟩

/-- In a single open neighborhood the contact set can be any compact set,
including a full horizontal interval. -/
theorem exists_thin_rectangles (hK : IsCompact K) {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hsub : ∀ x ∈ K, (x, (0 : ℝ)) ∈ W) (hε : 0 < ε) :
    ∃ t F, t < ε ∧ RectCover K t F ∧ ∀ p ∈ F, rect t p ⊆ W := by
  obtain ⟨t,F,ht,hc,h⟩ := exists_subordinate_rectangles hK
    (fun _ : Unit => hW) (fun _ _ _ hs => ⟨(),fun x hx => hsub x (hs hx)⟩) hε
  exact ⟨t,F,ht,hc,fun p hp => (h p hp).elim fun _ hi => hi⟩

/-- The connected case includes both singleton contacts and nondegenerate intervals. -/
theorem exists_single_rectangle (hK : IsCompact K) (hc : IsConnected K)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W)
    (hsub : ∀ x ∈ K, (x, (0 : ℝ)) ∈ W) (hε : 0 < ε) :
    ∃ t p, t < ε ∧ RectCover K t {p} ∧ rect t p ⊆ W := by
  obtain ⟨t,F,ht,h,hW'⟩ := exists_thin_rectangles hK hW hsub hε
  obtain ⟨p,rfl⟩ := h.singleton_of_connected hc
  exact ⟨t,p,ht,h,hW' p rfl⟩

/-- For a totally disconnected compact set even the diameters can be made
arbitrarily small while keeping each rectangle inside a single cover member. -/
theorem exists_small_rectangles (hK : IsCompact K) (hd : IsTotallyDisconnected K)
    (hU : ∀ i, IsOpen (U i)) (hsub : ∀ x ∈ K, ∃ i, (x, (0 : ℝ)) ∈ U i) (hε : 0 < ε) :
    ∃ t F, t < ε ∧ RectCover K t F ∧
      ∀ p ∈ F, Metric.diam (rect t p) < ε ∧ ∃ i, rect t p ⊆ U i := by
  let V := fun j : ι × ℝ => U j.1 ∩ ball (j.2, (0 : ℝ)) (ε / 4)
  have hV : ∀ j, IsOpen (V j) := fun j => (hU j.1).inter isOpen_ball
  have hq : 0 < ε / 4 := by linarith
  obtain ⟨t,F,ht,hc,hs⟩ := exists_subordinate_rectangles hK hV (by
    intro a b hab h
    have ha := left_mem_Icc.mpr hab
    obtain ⟨i,hi⟩ := hsub a (h ha)
    refine ⟨(i,a),?_⟩
    intro x hx
    have he : x = a := hd _ h isPreconnected_Icc hx ha
    subst x
    exact ⟨hi,mem_ball_self hq⟩) hε
  refine ⟨t,F,ht,hc,?_⟩
  intro p hp
  obtain ⟨j,hj⟩ := hs p hp
  refine ⟨?_,j.1,hj.trans inter_subset_left⟩
  exact ((Metric.diam_mono (hj.trans inter_subset_right) isBounded_ball).trans
    (Metric.diam_ball hq.le)).trans_lt (by linarith)

end Quadrisecants.Rectangles
