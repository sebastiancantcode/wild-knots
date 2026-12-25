module

public import WildKnot.Cut
public import Mathlib.Topology.Homotopy.Basic

@[expose] public section

/-!
# Proper homotopy of the height on the terminal component

Height on the open terminal ray is properly homotopic to an increasing
homeomorphism. The straight interpolation keeps the endpoint fixed, and
a lower bound independent of time controls escape at the positive end.
This is the geometric input to a degree-one argument.
-/

open Topology Set unitInterval

namespace WildKnot.Cut
noncomputable section

private theorem locally_proper {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {f : X → Y} (hf : Continuous f)
    (h : ∀ y : Y, ∃ (V : Set Y) (K : Set X),
      IsOpen V ∧ y ∈ V ∧ IsCompact K ∧ f ⁻¹' V ⊆ K) :
    IsProperMap f := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hf,fun s hs => closure_subset_iff_isClosed.mp ?_,?_⟩
  · intro y hy
    obtain ⟨V,K,ho,hv,hk,hh⟩ := h y
    have sub : V ∩ f '' s ⊆ f '' (K ∩ s) := by
      rintro _ ⟨hu,x,hx,rfl⟩
      exact ⟨x,⟨hh hu,hx⟩,rfl⟩
    exact image_mono inter_subset_right (closure_minimal sub
      ((hk.inter_right hs).image hf).isClosed (ho.inter_closure ⟨hv,hy⟩))
  · intro y
    obtain ⟨V,K,_,hv,hk,hh⟩ := h y
    exact hk.of_isClosed_subset (isClosed_singleton.preimage hf)
      ((preimage_mono (singleton_subset_iff.mpr hv)).trans hh)

namespace Line
variable {Z : Type*} [TopologicalSpace Z] {η : ℝ} (L : Line Z η) (b : ℝ)

/-- The height of the terminal component. -/
def projection : C(↥(Ioi (L.last b)), ↥(Ioi b)) where
  toFun u := ⟨L.height u,L.after u.property⟩
  continuous_toFun := (L.cont.comp continuous_subtypeVal).subtype_mk _

def straight : C(↥(Ioi (L.last b)), ↥(Ioi b)) :=
  ⟨translate (L.last b) b, (translate _ _).continuous⟩

theorem straight_inc : StrictMono (L.straight b) := by
  intro x y h
  exact add_lt_add_right (show x.val < y.val from h) _

def interpolate (p : I × ℝ) : ℝ :=
  (1 - p.1.val) * L.height p.2 + p.1.val * (b - L.last b + p.2)

theorem interpolate_cont : Continuous (L.interpolate b) := by
  unfold interpolate
  exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
    (L.cont.comp continuous_snd)).add
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_const.add continuous_snd))

theorem interpolate_left (t : I) : L.interpolate b (t, L.last b) = b := by
  simp only [interpolate, last_eq, sub_add_cancel]
  ring

private theorem convex_gt {x y z : ℝ} (hx : z < x) (hy : z < y) (t : I) :
    z < (1 - t.val)*x + t.val*y := by
  have h := mul_nonneg (sub_nonneg.mpr t.property.2) (sub_nonneg.mpr hx.le)
  have h' := mul_nonneg t.property.1 (sub_nonneg.mpr hy.le)
  rcases t.property.1.eq_or_lt with ht | ht
  · rw [← ht]
    linarith
  · linarith [mul_pos ht (sub_pos.mpr hy)]

theorem interpolate_lower (p : I × ℝ) : p.2 - η < L.interpolate b p := by
  apply convex_gt (L.above _)
  linarith [L.last_bound b]

theorem interpolate_gt (p : I × ↥(Ioi (L.last b))) :
    b < L.interpolate b (p.1,p.2.val) := by
  apply convex_gt (L.after p.2.property)
  linarith [show L.last b < p.2.val from p.2.property]

def deformation : (L.projection b).Homotopy (L.straight b) where
  toFun p := ⟨L.interpolate b (p.1,p.2.val), L.interpolate_gt b p⟩
  continuous_toFun := ((L.interpolate_cont b).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    change L.interpolate b (0,x.val) = L.height x
    simp [interpolate]
  map_one_left x := by
    apply Subtype.ext
    change L.interpolate b (1,x.val) = b - L.last b + x.val
    simp [interpolate]

theorem compact_slab {c d : ℝ} (hc : b < c) :
    IsCompact {p | ((L.deformation b) p).val ∈ Icc c d} := by
  let inclusion : I × ↥(Ioi (L.last b)) → I × ℝ := Prod.map id Subtype.val
  have emb : IsEmbedding inclusion := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  rw [emb.isCompact_iff]
  have eq : inclusion '' {p | ((L.deformation b) p).val ∈ Icc c d} =
      (univ ×ˢ Icc (L.last b) (d+η)) ∩ (L.interpolate b ⁻¹' Icc c d) := by
    ext ⟨t,u⟩
    constructor
    · rintro ⟨⟨s,x⟩,hx,e⟩
      change (s,x.val) = (t,u) at e
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      change L.interpolate b (s,x.val) ∈ Icc c d at hx
      have hl := L.interpolate_lower b (s,x.val)
      exact ⟨⟨mem_univ _, ⟨le_of_lt x.property, by
        change x.val ≤ d + η
        change x.val - η < _ at hl
        linarith [hx.2]⟩⟩,hx⟩
    · rintro ⟨⟨_,hu⟩,he⟩
      have h : L.last b < u := by
        have h' : c ≤ L.interpolate b (t,u) := he.1
        refine lt_of_le_of_ne hu.1 ?_
        rintro rfl
        rw [L.interpolate_left b] at h'
        exact hc.not_ge h'
      exact ⟨⟨t,⟨u,h⟩⟩, he, rfl⟩
  rw [eq]
  exact (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_Icc.preimage (L.interpolate_cont b))

/-- The height and the translation are properly homotopic on the open rays. -/
theorem proper_deformation : IsProperMap (L.deformation b) := by
  apply locally_proper (L.deformation b).continuous
  intro y
  obtain ⟨c,hc,hcy⟩ := exists_between (show b < y.val from y.property)
  let d := y.val + 1
  have hd : y.val < d := lt_add_one _
  refine ⟨Subtype.val ⁻¹' Ioo c d, _, isOpen_Ioo.preimage continuous_subtypeVal, ⟨hcy,hd⟩,
    L.compact_slab b (d := d) hc,?_⟩
  rintro p ⟨h₁,h₂⟩
  exact ⟨le_of_lt h₁,le_of_lt h₂⟩

end Line
end
end WildKnot.Cut
