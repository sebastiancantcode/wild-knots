module

public import Simple.WholeCylinder
public import WildKnot.CutComparisonWindow
public import WildKnot.GraphLabelMapLabels
public import WildKnot.GraphLabelNatural

@[expose] public section

/-!
# Vanishing in a sufficiently thin tube

Use the full angular cylinder. Its omitted subspace is empty.
The character in the meridian direction may be any continuous phase
on the complement. There is no extension assumption on the knot.
-/

namespace WildKnot.Simple
open Set Topology Standard TubeLift Cut Cut.GraphBridge
noncomputable section
variable {W : Window} {H : Set (ℂ × ℝ)} {K : Curves} {η : ℝ}

private def total (C : W.Coordinates K η) (χ : W.Character K) : Data η where
  line := C.line
  period := (C.periodic χ).period
  H := univ
  G := ∅
  stableH := fun _ => mapsTo_univ _ _
  stableG := fun _ _ h => h.elim
  phase := χ.phase
  continuous := by
    rw [← compl_eq_univ_sdiff]
    exact (C.periodic χ).continuous
  invariant := χ.phase_invariant

private theorem coordinates_on_complement (hc : IsCompact H) (hp : ContinuousOn W.place H)
    (hj : InjOn W.place H) (hu : W.place '' H = univ) (hi : range K ⊆ interior H)
    (p : C(↥(H \ range K),Energy.Target)) :
    ∃ (a : C(↥(H \ range K),Solid)) (χ : W.Character K), IsEmbedding a ∧
      (∀ x, a x = W.place x.val) ∧ (range a = (W.place '' range K)ᶜ) ∧
      (∀ x, χ.val (a x) = (p x).2) := by
  classical
  let : CompactSpace H := isCompact_iff_compactSpace.mp hc
  let f : H → Solid := fun z => W.place z.val
  have hf : Function.Bijective f := by
    refine ⟨fun _ x h => Subtype.ext (hj (Subtype.property _) x.property h),fun y => ?_⟩
    obtain ⟨x,hx,he⟩ := (show y ∈ W.place '' H by rw [hu]; trivial)
    exact ⟨⟨x,hx⟩,he⟩
  let e : H ≃ₜ Solid := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    hp.domRestrict
  let a : C(↥(H \ range K),Solid) := e.toContinuousMap.comp (.inclusion sdiff_subset)
  have emb : IsEmbedding a := e.isEmbedding.comp (IsEmbedding.inclusion sdiff_subset)
  have he : ∀ x, a x = W.place x.val := fun _ => rfl
  have hr : range a = (W.place '' range K)ᶜ := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩ ⟨z,hz,eq⟩
      exact y.property.2 ((hj (interior_subset (hi hz)) y.property.1 eq) ▸ hz)
    · intro hx
      have ne : (e.symm x).val ∉ range K := fun h => hx ⟨_,h,e.apply_symm_apply _⟩
      exact ⟨⟨_,(e.symm x).property,ne⟩,e.apply_symm_apply _⟩
  let χ (y : Solid) : Angle :=
    if h : y ∈ range a then (p (emb.toHomeomorph.symm ⟨y,h⟩)).2 else 0
  have hχ : ContinuousOn χ (W.place '' range K)ᶜ := by
    rw [← hr,continuousOn_iff_continuous_domRestrict]
    exact (p.continuous.snd.comp emb.toHomeomorph.symm.continuous).congr
      (fun x => by
        change (p (emb.toHomeomorph.symm x)).2 = χ x.val
        dsimp only [χ]
        rw [dite_eq_left x.property])
  refine ⟨a,⟨χ,hχ⟩,emb,he,hr,fun x => ?_⟩
  change χ (a x) = _
  dsimp only [χ]
  rw [dite_eq_left (mem_range_self x),IsEmbedding.toHomeomorph_symm_apply]

private theorem tube_vanish_data (hc : IsCompact H) (hp : ContinuousOn W.place H)
    (hj : InjOn W.place H) (hu : W.place '' H = univ)
    {r : ℕ} (hi : range K ⊆ interior H) (fit : W.Fits K η) (he : IsEmbedding K)
    (hr : 0 < r) (cost : (r:ℝ)*η ≤ 1/32)
    (p : C(↥(H \ range K),Energy.Target)) (ha : ∀ x, (p x).1 = (W.place x.val).1) :
    ∃ L : Data η, L.H = univ ∧
      (∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(L.line.curve u).2.val‖ ≤ d) ∧
      Nonempty ((punctured L r).H₁ ≃ₗ[Coeff] (Energy.cells p r).all.H₁) := by
  have hη : η < 1/4 := by
    have hh : (1:ℝ) ≤ r := by exact_mod_cast hr
    have hn : 0 ≤ η := dist_nonneg.trans (fit 1).2.le
    linarith [le_mul_of_one_le_left hn hh]
  let C := W.coordinates fit (by linarith) he
  obtain ⟨a,χ,emb,hx,hm,hχ⟩ := coordinates_on_complement hc hp hj hu hi p
  let F : LabelMap (total C χ) ↥(H \ range K) p := {
    place := a
    emb := emb
    over := by
      intro y
      change y ∈ (univ : Set Orbit.Space) \ range C.line.curve ↔ down y ∈ range a
      rw [hm,C.full,← compl_eq_univ_sdiff]
      rfl
    phase := by
      intro y x h
      change (p x).2 = χ.phase (Singular.diskIncl y)
      rw [χ.phase_disk,h,hχ]
    height := fun x => (ha x).trans (congrArg Prod.fst (hx x).symm)
    bound := hη }
  exact ⟨total C χ,rfl,C.radius,⟨F.labels.equiv r⟩⟩

/-- For each exponent, all knots in this tube with sufficiently small
angular error have zero completed first homology in the tube. -/
theorem tube_vanish (hc : IsCompact H) (hp : ContinuousOn W.place H)
    (hj : InjOn W.place H) (hu : W.place '' H = univ)
    {r : ℕ} (hi : range K ⊆ interior H) (fit : W.Fits K η) (he : IsEmbedding K)
    (hr : 0 < r) (cost : (r:ℝ)*η ≤ 1/32)
    (p : C(↥(H \ range K),Energy.Target)) (ha : ∀ x, (p x).1 = (W.place x.val).1) :
    Subsingleton (Energy.cells p r).all.H₁ := by
  obtain ⟨L,h,rad,⟨e⟩⟩ := tube_vanish_data hc hp hj hu hi fit he hr cost p ha
  have := whole_vanish hr cost h rad
  exact e.surjective.subsingleton

end
end WildKnot.Simple
