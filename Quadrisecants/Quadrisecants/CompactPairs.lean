import Quadrisecants.Matching
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Compact components of the ordered coincidence set (§2.4)

The projections determine two separated compact parameter intervals.
Enlarging them gives a compact space of pairs homeomorphic to the
intersection of the two path images. This identifies the component
in the target and keeps the four endpoint images out of it.
-/

namespace Quadrisecants.CompactPairs

open Set Matching

section CompactMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {S : Set X} {f : X → Y}

private theorem on_image (hk : IsCompact S) (hc : ContinuousOn f S) (hi : InjOn f S) :
    ∃ e : S ≃ₜ (f '' S), ∀ x : S, (e x).val = f x := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hk
  have he := hc.domRestrict.isClosedEmbedding
    (fun x y h => Subtype.ext (hi x.2 y.2 h))
  exact ⟨he.toIsEmbedding.toHomeomorph.trans (.setCongr (range_domRestrict f S)), fun _ => rfl⟩

omit [T2Space Y] in
private theorem transport_component {U : Set Y} (e : S ≃ₜ U)
    (he : ∀ x : S, (e x).val = f x) {x : X} (hx : x ∈ S) :
    f '' connectedComponentIn S x = connectedComponentIn U (f x) := by
  let p : S := ⟨x, hx⟩
  have hy : f x ∈ U := (he p) ▸ (e p).property
  have h := e.image_connectedComponentIn (mem_univ p)
  rw [connectedComponentIn_univ, image_univ, e.surjective.range_eq, connectedComponentIn_univ] at h
  have heq : e p = ⟨f x, hy⟩ := Subtype.ext (he p)
  rw [heq] at h
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image hy, ← h,
    image_image, image_image]
  exact image_congr fun y _ => (he y).symm

end CompactMaps

variable {Y : Type*} {h : ℝ → Y} {T : Set ℝ} {C : Set (ℝ × ℝ)}
  {p : ℝ × ℝ}

/-- Both projections are homeomorphisms onto disjoint closed intervals.
The intervals are allowed to be singletons. -/
theorem projection_intervals (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hc : IsConnected C) (hk : IsCompact C) (hs : C ⊆ pairs h T) :
    ∃ a b c d : ℝ, a ≤ b ∧ b < c ∧ c ≤ d ∧
      Prod.fst '' C = Icc a b ∧ Prod.snd '' C = Icc c d ∧
      (∃ e : C ≃ₜ Icc a b, ∀ z : C, (e z).val = z.val.1) ∧
      (∃ e : C ≃ₜ Icc c d, ∀ z : C, (e z).val = z.val.2) := by
  let A := Prod.fst '' C
  let B := Prod.snd '' C
  have hA : IsConnected A := hc.image _ continuous_fst.continuousOn
  have hB : IsConnected B := hc.image _ continuous_snd.continuousOn
  have kA := hk.image continuous_fst
  have kB := hk.image continuous_snd
  have eA := eq_Icc_of_connected_compact hA kA
  have eB := eq_Icc_of_connected_compact hB kB
  obtain ⟨hi, hj, hd⟩ := pair_projections htwo hs
  obtain ⟨f, hf⟩ := on_image hk continuous_fst.continuousOn hi
  obtain ⟨g, hg⟩ := on_image hk continuous_snd.continuousOn hj
  have hab : sInf A ≤ sSup A := nonempty_Icc.mp (eA ▸ hA.nonempty)
  have hcd : sInf B ≤ sSup B := nonempty_Icc.mp (eB ▸ hB.nonempty)
  refine ⟨_, _, _, _, hab, ?_, hcd, eA, eB,
    ⟨f.trans (.setCongr eA), hf⟩, ⟨g.trans (.setCongr eB), hg⟩⟩
  obtain ⟨q, hq, he⟩ := kB.sInf_mem hB.nonempty
  have hqa : q.1 ∈ Icc (sInf A) (sSup A) := eA ▸ mem_image_of_mem Prod.fst hq
  apply lt_of_not_ge
  intro hge
  have hqb : sInf B ∈ A := by
    rw [eA]
    exact ⟨hqa.1.trans (((hs hq).2.1.le).trans he.le), hge⟩
  exact Set.disjoint_left.mp hd hqb (kB.sInf_mem hB.nonempty)

private theorem enlarge {a b : ℝ} {U : Set ℝ} (hab : a ≤ b) (ho : IsOpen U)
    (hs : Icc a b ⊆ U) :
    ∃ l r : ℝ, l < a ∧ b < r ∧ Icc l r ⊆ U := by
  obtain ⟨l, u, h₁, h₂, h₃⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds (hs (left_mem_Icc.mpr hab)))
  obtain ⟨v, r, h₄, h₅, h₆⟩ :=
    exists_Icc_mem_subset_of_mem_nhds (ho.mem_nhds (hs (right_mem_Icc.mpr hab)))
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at h₂ h₅
  refine ⟨l, r, h₂.1, h₅.2, ?_⟩
  intro x hx
  rcases le_total x a with h | h
  · exact h₃ ⟨hx.1, h.trans h₁.2⟩
  rcases le_total x b with hx' | hx'
  · exact hs ⟨h, hx'⟩
  exact h₆ ⟨h₄.1.trans hx', hx.2⟩

/-- Two nondegenerate enlarged intervals in the domain. -/
structure Windows (T : Set ℝ) (C : Set (ℝ × ℝ)) where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  bc : b < c
  cd : c < d
  left : Icc a b ⊆ T
  right : Icc c d ⊆ T
  inside : C ⊆ Ioo a b ×ˢ Ioo c d

theorem windows (ho : IsOpen T) (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hc : IsConnected C) (hk : IsCompact C) (hs : C ⊆ pairs h T) :
    Nonempty (Windows T C) := by
  obtain ⟨a, b, c, d, hab, hbc, hcd, eA, eB, _, _⟩ := projection_intervals htwo hc hk hs
  obtain ⟨m, hm, hm'⟩ := exists_between hbc
  have hA : Icc a b ⊆ T ∩ Iio m := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := eA.symm.subset hx
    exact ⟨(hs hz).1.1, hx.2.trans_lt hm⟩
  have hB : Icc c d ⊆ T ∩ Ioi m := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := eB.symm.subset hx
    exact ⟨(hs hz).1.2, hm'.trans_le hx.1⟩
  obtain ⟨l, r, hl, hr, hI⟩ := enlarge hab (ho.inter isOpen_Iio) hA
  obtain ⟨u, v, hu, hv, hJ⟩ := enlarge hcd (ho.inter isOpen_Ioi) hB
  have hlr := (hl.trans_le hab).trans hr
  have huv := (hu.trans_le hcd).trans hv
  have hrm : r < m := (hI (right_mem_Icc.mpr hlr.le)).2
  have hmu : m < u := (hJ (left_mem_Icc.mpr huv.le)).2
  refine ⟨⟨l, r, u, v, hlr, hrm.trans hmu, huv, hI.trans inter_subset_left,
    hJ.trans inter_subset_left, ?_⟩⟩
  intro z hz
  have hx := eA.subset (mem_image_of_mem Prod.fst hz)
  have hy := eB.subset (mem_image_of_mem Prod.snd hz)
  exact ⟨⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩, ⟨hu.trans_le hy.1, hy.2.trans_lt hv⟩⟩

variable [TopologicalSpace Y] [T2Space Y]

/-- The common value set of a compact connected family is a singleton
or a simple arc, parametrized injectively by the first projection. -/
theorem point_or_arc (hh : ContinuousOn h T) (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hc : IsConnected C) (hk : IsCompact C) (hs : C ⊆ pairs h T) :
    (∃ y : Y, (h ∘ Prod.fst) '' C = {y}) ∨
      Nonempty (Icc (0 : ℝ) 1 ≃ₜ ((h ∘ Prod.fst) '' C)) := by
  obtain ⟨a, b, _, _, hab, _, _, eA, _, _, _⟩ := projection_intervals htwo hc hk hs
  have hf : InjOn h (Prod.fst '' C) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
    exact congrArg Prod.fst (unique_pair htwo (hs hx) (hs hy) he)
  have ht : Prod.fst '' C ⊆ T := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hs hx).1.1
  rw [image_comp]
  obtain ⟨e, _⟩ := on_image (hk.image continuous_fst) (hh.mono ht) hf
  rcases hab.eq_or_lt with rfl | hab
  · left
    exact ⟨h a, by rw [eA, Icc_self, image_singleton]⟩
  exact .inr ⟨(iccHomeoI a b hab).symm.trans ((Homeomorph.setCongr eA.symm).trans e)⟩

namespace Windows

variable (w : Windows T C)

def cross (w : Windows T C) (h : ℝ → Y) : Set (ℝ × ℝ) :=
  pairs h T ∩ (Icc w.a w.b ×ˢ Icc w.c w.d)

omit [TopologicalSpace Y] [T2Space Y] in
theorem cross_eq (h : ℝ → Y) :
    w.cross h = {z ∈ Icc w.a w.b ×ˢ Icc w.c w.d | h z.1 = h z.2} := by
  ext z
  constructor
  · exact fun hz => ⟨hz.2, hz.1.2.2⟩
  · rintro ⟨⟨hx, hy⟩, he⟩
    exact ⟨⟨⟨w.left hx, w.right hy⟩, (hx.2.trans_lt w.bc).trans_le hy.1, he⟩, hx, hy⟩

omit [TopologicalSpace Y] [T2Space Y] in
theorem subset_cross (hs : C ⊆ pairs h T) : C ⊆ w.cross h := by
  intro z hz
  exact ⟨hs hz, Ioo_subset_Icc_self (w.inside hz).1, Ioo_subset_Icc_self (w.inside hz).2⟩

theorem compact_cross (hh : ContinuousOn h T) : IsCompact (w.cross h) := by
  rw [w.cross_eq]
  apply (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset _ (sep_subset _ _)
  exact (isClosed_Icc.prod isClosed_Icc).isClosed_eq
    (hh.comp continuousOn_fst (fun _ hz => w.left hz.1))
    (hh.comp continuousOn_snd (fun _ hz => w.right hz.2))

omit [TopologicalSpace Y] [T2Space Y] in
theorem cross_image (h : ℝ → Y) :
    (h ∘ Prod.fst) '' w.cross h = h '' Icc w.a w.b ∩ h '' Icc w.c w.d := by
  rw [w.cross_eq]
  apply Subset.antisymm
  · rintro _ ⟨p, ⟨⟨hx, hy⟩, he⟩, rfl⟩
    exact ⟨⟨p.1, hx, rfl⟩, ⟨p.2, hy, he.symm⟩⟩
  · rintro _ ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    exact ⟨(x,y), ⟨⟨hx, hy⟩, he.symm⟩, rfl⟩

theorem cross_homeomorph (hh : ContinuousOn h T)
    (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2) :
    ∃ e : w.cross h ≃ₜ ↥(h '' Icc w.a w.b ∩ h '' Icc w.c w.d),
      ∀ z : w.cross h, (e z).val = h z.val.1 := by
  have hc : ContinuousOn (h ∘ Prod.fst) (w.cross h) :=
    hh.comp continuousOn_fst fun _ hz => w.left hz.2.1
  have hi : InjOn (h ∘ Prod.fst) (w.cross h) :=
    fun _ hx _ hy he => unique_pair htwo hx.1 hy.1 he
  obtain ⟨e, he⟩ := on_image (w.compact_cross hh) hc hi
  exact ⟨e.trans (.setCongr (w.cross_image h)), he⟩

omit [TopologicalSpace Y] [T2Space Y] in
theorem cross_component (hp : p ∈ pairs h T) (he : C = connectedComponentIn (pairs h T) p) :
    C = connectedComponentIn (w.cross h) p := by
  have hs : C ⊆ pairs h T := he ▸ connectedComponentIn_subset _ _
  have hc : IsPreconnected C := he ▸ isPreconnected_connectedComponentIn
  have hx : p ∈ C := he ▸ mem_connectedComponentIn hp
  exact Subset.antisymm (hc.subset_connectedComponentIn hx (w.subset_cross hs))
    ((connectedComponentIn_mono p inter_subset_left).trans he.symm.subset)

theorem image_component (hh : ContinuousOn h T)
    (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hp : p ∈ pairs h T) (he : C = connectedComponentIn (pairs h T) p) :
    (h ∘ Prod.fst) '' C =
      connectedComponentIn (h '' Icc w.a w.b ∩ h '' Icc w.c w.d) (h p.1) := by
  have hs : C ⊆ pairs h T := he ▸ connectedComponentIn_subset _ _
  have hx : p ∈ C := he ▸ mem_connectedComponentIn hp
  obtain ⟨e, hf⟩ := w.cross_homeomorph hh htwo
  exact (congrArg (Set.image (h ∘ Prod.fst)) (w.cross_component hp he)).trans
    (transport_component (f := h ∘ Prod.fst) e hf (w.subset_cross hs hx))

omit [TopologicalSpace Y] [T2Space Y] in
/-- Any occurrence in the enlarged intervals of a value on the
component is already on its corresponding projection. -/
theorem endpoints_miss (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hs : C ⊆ pairs h T) :
    Disjoint ((h ∘ Prod.fst) '' C) {h w.a, h w.b, h w.c, h w.d} := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, hz, rfl⟩
  have hx := (w.inside hz).1
  have hy := (w.inside hz).2
  have first (x : ℝ) (hmem : x ∈ Icc w.a w.b) (he : h z.1 = h x) : z.1 = x := by
    have hzx : (x,z.2) ∈ pairs h T :=
      ⟨⟨w.left hmem, (hs hz).1.2⟩, (hmem.2.trans_lt w.bc).trans hy.1, he.symm.trans (hs hz).2.2⟩
    exact congrArg Prod.fst (unique_pair htwo (hs hz) hzx he)
  have second (x : ℝ) (hmem : x ∈ Icc w.c w.d) (he : h z.1 = h x) : z.2 = x := by
    have hzx : (z.1,x) ∈ pairs h T :=
      ⟨⟨(hs hz).1.1, w.right hmem⟩, (hx.2.trans w.bc).trans_le hmem.1, he⟩
    exact congrArg Prod.snd (unique_pair htwo (hs hz) hzx rfl)
  rintro (he | he | he | he)
  · exact hx.1.ne' (first _ (left_mem_Icc.mpr w.ab.le) he)
  · exact hx.2.ne (first _ (right_mem_Icc.mpr w.ab.le) he)
  · exact hy.1.ne' (second _ (left_mem_Icc.mpr w.cd.le) he)
  · exact hy.2.ne (second _ (right_mem_Icc.mpr w.cd.le) he)

end Windows

/-- Locate a compact component as a component of a compact intersection
of path images, away from their endpoints. -/
theorem locate (ho : IsOpen T) (hh : ContinuousOn h T)
    (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (hp : p ∈ pairs h T) (he : C = connectedComponentIn (pairs h T) p) (hk : IsCompact C) :
    ∃ w : Windows T C,
      IsCompact (h '' Icc w.a w.b ∩ h '' Icc w.c w.d) ∧
      (h ∘ Prod.fst) '' C =
        connectedComponentIn (h '' Icc w.a w.b ∩ h '' Icc w.c w.d) (h p.1) ∧
      Disjoint ((h ∘ Prod.fst) '' C) {h w.a, h w.b, h w.c, h w.d} ∧
      ((∃ y : Y, (h ∘ Prod.fst) '' C = {y}) ∨
        Nonempty (Icc (0 : ℝ) 1 ≃ₜ ((h ∘ Prod.fst) '' C))) := by
  have hs : C ⊆ pairs h T := he ▸ connectedComponentIn_subset _ _
  have hc : IsConnected C := he ▸ isConnected_connectedComponentIn_iff.mpr hp
  obtain ⟨w⟩ := windows ho htwo hc hk hs
  refine ⟨w, ?_, w.image_component hh htwo hp he, w.endpoints_miss htwo hs,
    point_or_arc hh htwo hc hk hs⟩
  exact (isCompact_Icc.image_of_continuousOn (hh.mono w.left)).inter
    (isCompact_Icc.image_of_continuousOn (hh.mono w.right))

section Cover

open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- In a compact Hausdorff space, any open neighborhood of a component
contains a clopen neighborhood of the component. -/
theorem clopen_between [T2Space X] [CompactSpace X] {x : X} {U : Set X} (ho : IsOpen U)
    (hs : connectedComponent x ⊆ U) :
    ∃ V : Set X, IsClopen V ∧ connectedComponent x ⊆ V ∧ V ⊆ U := by
  let A := {V : Set X // IsClopen V ∧ x ∈ V}
  have hd : Disjoint Uᶜ (⋂ i : A, i.val) := by
    rw [← connectedComponent_eq_iInter_isClopen]
    exact Set.disjoint_left.mpr fun _ hn hx => hn (hs hx)
  obtain ⟨F, hf⟩ := ho.isClosed_compl.isCompact.elim_finite_subfamily_closed
    (fun i : A => i.val) (fun i => i.2.1.isClosed) hd
  refine ⟨⋂ i ∈ F, i.val, isClopen_biInter_finset (fun i _ => i.2.1), ?_, ?_⟩
  · exact subset_iInter₂ fun i _ => i.2.1.connectedComponent_subset i.2.2
  · intro y hy
    exact Classical.byContradiction fun hn => Set.disjoint_left.mp hf hn hy

/-- Ambient version. The trace on the compact set is compact and
relatively open, so it is also relatively closed. -/
theorem compact_trace [T2Space X] {S U : Set X} {x : X} (hk : IsCompact S)
    (hx : x ∈ S) (ho : IsOpen U) (hs : connectedComponentIn S x ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ connectedComponentIn S x ⊆ V ∧ V ⊆ U ∧ IsCompact (S ∩ V) := by
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hk
  rw [connectedComponentIn_eq_image hx] at hs ⊢
  obtain ⟨W, hw, hw₁, hw₂⟩ :=
    clopen_between (ho.preimage continuous_subtype_val) (image_subset_iff.mp hs)
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hw.isOpen
  refine ⟨V ∩ U, hv.inter ho, subset_inter (image_subset_iff.mpr hw₁) hs,
    inter_subset_right, ?_⟩
  have he : S ∩ (V ∩ U) = S ∩ V := by
    exact Subset.antisymm (fun _ h => ⟨h.1, h.2.1⟩)
      (fun y hy => ⟨hy.1, hy.2, hw₂ (show (⟨y,hy.1⟩ : S) ∈ Subtype.val ⁻¹' V from hy.2)⟩)
  rw [he, ← Subtype.image_preimage_coe]
  exact hw.isClosed.isCompact.image continuous_subtype_val

/-- Retain the supplied family of neighborhoods, so any additional chart
or splitting data attached to its members remain available. Compact
clopen sets cannot contain a point of a noncompact component. -/
theorem countable_selection [SecondCountableTopology X] (F : Set (Set X))
    (hF : ∀ V ∈ F, IsCompact V ∧ IsClopen V)
    (hc : ∀ x : X, IsCompact (connectedComponent x) →
      ∃ V ∈ F, connectedComponent x ⊆ V) :
    ∃ G ⊆ F, G.Countable ∧ ⋃₀ G = {x : X | IsCompact (connectedComponent x)} := by
  obtain ⟨G, hg, hgF, he⟩ := isOpen_sUnion_countable F fun V hv => (hF V hv).2.isOpen
  refine ⟨G, hgF, hg, ?_⟩
  rw [he]
  apply Subset.antisymm
  · rintro x ⟨V, hv, hx⟩
    exact (hF V hv).1.of_isClosed_subset isClosed_connectedComponent
      ((hF V hv).2.connectedComponent_subset hx)
  · intro x hx
    obtain ⟨V, hv, hs⟩ := hc x hx
    exact ⟨V, hv, hs mem_connectedComponent⟩

end Cover

/-- For the coincidence set itself, compact clopen neighborhoods are
available inside the enlarged rectangles, even before constructing any
planar charts. The compact rectangle and the full pair set agree on its
open interior. -/
theorem compact_neighborhood (ho : IsOpen T) (hh : ContinuousOn h T)
    (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2)
    (x : pairs h T) (hk : IsCompact (connectedComponent x)) :
    ∃ V : Set (pairs h T), IsCompact V ∧ IsClopen V ∧ connectedComponent x ⊆ V := by
  let S := pairs h T
  let Q := connectedComponentIn S x.val
  have he : Q = Subtype.val '' connectedComponent x := connectedComponentIn_eq_image x.2
  have kQ : IsCompact Q := he.symm ▸ hk.image continuous_subtype_val
  have cQ : IsConnected Q := isConnected_connectedComponentIn_iff.mpr x.2
  have sQ : Q ⊆ pairs h T := connectedComponentIn_subset _ _
  obtain ⟨w⟩ := windows ho htwo cQ kQ sQ
  have hxc := w.subset_cross sQ (mem_connectedComponentIn x.2)
  have heq : Q = connectedComponentIn (w.cross h) x.val := w.cross_component x.2 rfl
  obtain ⟨U, hu, hq, hi, ku⟩ := compact_trace (w.compact_cross hh) hxc
    (isOpen_Ioo.prod isOpen_Ioo) (heq.symm.subset.trans w.inside)
  have hu' : Q ⊆ U := heq.subset.trans hq
  have ht : S ∩ U = w.cross h ∩ U := by
    refine Subset.antisymm ?_ (fun _ hy => ⟨hy.1.1, hy.2⟩)
    rintro y ⟨hy, hy'⟩
    exact ⟨⟨hy, Ioo_subset_Icc_self (hi hy').1, Ioo_subset_Icc_self (hi hy').2⟩, hy'⟩
  have kv : IsCompact ((Subtype.val : S → ℝ × ℝ) ⁻¹' U) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe, ht]
    exact ku
  exact ⟨_, kv, ⟨kv.isClosed, hu.preimage continuous_subtype_val⟩,
    image_subset_iff.mp (he.symm.subset.trans hu')⟩

/-- The union of compact components is exactly a countable union of
compact clopen subsets of the pair space. -/
theorem compact_component_cover (ho : IsOpen T) (hh : ContinuousOn h T)
    (htwo : ∀ v, {s ∈ T | h s = v}.encard ≤ 2) :
    ∃ G : Set (Set (pairs h T)), G.Countable ∧
      (∀ V ∈ G, IsCompact V ∧ IsClopen V) ∧
      ⋃₀ G = {x : pairs h T | IsCompact (connectedComponent x)} := by
  let F := {V : Set (pairs h T) | IsCompact V ∧ IsClopen V}
  have hc (x : pairs h T) (hx : IsCompact (connectedComponent x)) :
      ∃ V ∈ F, connectedComponent x ⊆ V := by
    obtain ⟨V, hk, hv, hs⟩ := compact_neighborhood ho hh htwo x hx
    exact ⟨V, ⟨hk, hv⟩, hs⟩
  obtain ⟨G, hs, hg, he⟩ := countable_selection F (fun _ hv => hv) hc
  exact ⟨G, hg, fun _ hv => hs hv, he⟩

end Quadrisecants.CompactPairs
