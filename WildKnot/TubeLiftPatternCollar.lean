module

public import WildKnot.FramingComplement

@[expose] public section

/-!
# Pushing a punctured tube out to its wall

In a parametrized solid torus with its central circle removed, expand
every nonzero radius linearly to one. This fixes the boundary and glues
to the identity outside the tube. The argument applies to any Hausdorff
ambient space in which the chart identifies the open disk bundle with
the interior of the image.
-/

namespace WildKnot.TubeLift.Collar
open Standard Framing Topology Set unitInterval
noncomputable section

def factor (t : I) (v : Disk) : ℝ := 1 - t.val + t.val / ‖v.val‖

theorem length {v : Disk} (h : v.val ≠ 0) (t : I) :
    ‖factor t v • v.val‖ = (1-t.val)*‖v.val‖ + t.val := by
  have hn : 0 ≤ factor t v :=
    add_nonneg (sub_nonneg.mpr t.property.2) (div_nonneg t.property.1 (norm_nonneg _))
  rw [norm_smul,Real.norm_of_nonneg hn,factor,add_mul,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]

def expand (t : I) (v : Disk) : Disk := ⟨factor t v • v.val, by
  rw [Metric.mem_closedBall,dist_zero_right]
  by_cases h : v.val = 0
  · simp [h]
  rw [length h]
  linarith [mul_le_mul_of_nonneg_left (norm_le v) (sub_nonneg.mpr t.property.2)]⟩

def radial (t : I) (v : Solid) : Solid := (v.1,expand t v.2)

theorem remains {v : Solid} (h : v.2.val ≠ 0) (t : I) : (radial t v).2.val ≠ 0 := by
  apply norm_pos_iff.mp
  change 0 < ‖factor t v.2 • v.2.val‖
  rw [length h]
  rcases t.property.1.eq_or_lt with ht|ht
  · rw [← ht,sub_zero,one_mul,add_zero]
    exact norm_pos_iff.mpr h
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr t.property.2) (norm_nonneg _)) ht

theorem initial (v : Solid) : radial 0 v = v := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [radial,expand,factor]

theorem terminal {v : Solid} (h : v.2.val ≠ 0) :
    ‖(radial 1 v).2.val‖ = 1 := by
  change ‖factor 1 v.2 • v.2.val‖ = 1
  rw [length h]
  simp

theorem unit (t : I) {v : Solid} (h : ‖v.2.val‖ = 1) : radial t v = v := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [radial,expand,factor,h]

theorem radial_cont {A : Type} [TopologicalSpace A] {t : A → I} {v : A → Solid}
    (ht : Continuous t) (hv : Continuous v) (hp : ∀ a, (v a).2.val ≠ 0) :
    Continuous (fun a => radial (t a) (v a)) := by
  have h := continuous_subtypeVal.comp ht
  have g := continuous_subtypeVal.comp hv.snd
  exact hv.fst.prodMk ((((continuous_const.sub h).add
    (h.div₀ g.norm (fun a => norm_ne_zero_iff.mpr (hp a)))).smul g).subtype_mk _)

variable {X : Type} [TopologicalSpace X] (f : C(Solid,X)) (hf : IsEmbedding f)

/-- The exterior with the torus boundary retained. -/
abbrev Shell := {x : X // x ∉ interior (range f)}

def HasInterior : Prop := ∀ v, f v ∈ interior (range f) ↔ dist v.2 center < 1

variable (hi : HasInterior f)

theorem interior_iff (v : Solid) (hi : HasInterior f) :
    f v ∈ interior (range f) ↔ ‖v.2.val‖ < 1 := by
  rw [hi v]
  change dist v.2.val (0:ℂ) < 1 ↔ _
  rw [dist_zero_right]

theorem outside_iff (hf : IsEmbedding f) (v : Solid) :
    f v ∉ range (f.comp axis) ↔ v.2.val ≠ 0 := by
  constructor
  · intro h hh
    apply h
    exact ⟨v.1,congrArg f (Prod.ext rfl (Subtype.ext hh.symm))⟩
  · rintro h ⟨a,ha⟩
    exact h (congrArg (fun z : Solid => z.2.val) (hf.injective ha).symm)

theorem contains_core (hi : HasInterior f) : range (f.comp axis) ⊆ interior (range f) := by
  rintro _ ⟨u,rfl⟩
  exact (hi (axis u)).mpr (by simp [axis])

def includeShell (hi : HasInterior f) : C(Shell f,Outside f) :=
  ⟨fun x => ⟨x.val,fun h => x.property (contains_core f hi h)⟩, by fun_prop⟩

open scoped Classical in
def slide (hf : IsEmbedding f) (t : I) (x : X) : X :=
  if h : x ∈ range f then f (radial t (hf.toHomeomorph.symm ⟨x,h⟩)) else x

theorem slide_in (t : I) (v : Solid) : slide f hf t (f v) = f (radial t v) := by
  rw [slide,dite_eq_left (mem_range_self v),IsEmbedding.toHomeomorph_symm_apply]

theorem slide_out (t : I) {x : X} (h : x ∉ range f) : slide f hf t x = x := by
  rw [slide,dite_eq_right h]

theorem fixed (hi : HasInterior f) (t : I) {x : X} (h : x ∉ interior (range f)) :
    slide f hf t x = x := by
  by_cases hx : x ∈ range f
  · obtain ⟨v,rfl⟩ := hx
    rw [interior_iff f v hi] at h
    rw [slide_in,unit t (le_antisymm (norm_le _) (le_of_not_gt h))]
  exact slide_out f hf t hx

theorem slide_zero (x : X) : slide f hf 0 x = x := by
  by_cases hx : x ∈ range f
  · obtain ⟨v,rfl⟩ := hx
    rw [slide_in,initial]
  exact slide_out f hf _ hx

theorem slide_one (hi : HasInterior f) (x : Outside f) :
    slide f hf 1 x.val ∉ interior (range f) := by
  by_cases hx : x.val ∈ range f
  · obtain ⟨v,hv⟩ := hx
    have h := x.property
    rw [← hv,outside_iff f hf] at h
    rw [← hv,slide_in,interior_iff f _ hi,terminal h]
    exact lt_irrefl _
  rw [slide_out f hf 1 hx]
  exact fun h => hx (interior_subset h)

theorem slide_preserves (t : I) (x : Outside f) :
    slide f hf t x.val ∉ range (f.comp axis) := by
  by_cases hx : x.val ∈ range f
  · obtain ⟨v,hv⟩ := hx
    have h := x.property
    rw [← hv,outside_iff f hf] at h
    rw [← hv,slide_in,outside_iff f hf]
    exact remains h t
  rw [slide_out f hf t hx]
  exact x.property

variable [T2Space X]

theorem slide_cont (hi : HasInterior f) :
    Continuous fun p : I × Outside f => slide f hf p.1 p.2.val := by
  let u (p : I × Outside f) := p.2.val
  have hu : Continuous u := continuous_subtypeVal.comp continuous_snd
  let A := u ⁻¹' range f
  let B := u ⁻¹' (interior (range f))ᶜ
  have hA : IsClosed A := (isCompact_range f.continuous).isClosed.preimage hu
  have hB : IsClosed B := isOpen_interior.isClosed_compl.preimage hu
  have hAB : A ∪ B = univ := by
    apply eq_univ_of_forall
    intro p
    rcases em (u p ∈ interior (range f)) with h|h
    · exact Or.inl (show u p ∈ range f from interior_subset h)
    · exact Or.inr h
  rw [← continuousOn_univ,← hAB,continuousOn_union_iff_of_isClosed hA hB]
  constructor
  · let v (p : A) : Solid := hf.toHomeomorph.symm ⟨u p.val,p.property⟩
    have hv : Continuous v :=
      hf.toHomeomorph.symm.continuous.comp ((hu.comp continuous_subtypeVal).subtype_mk _)
    have he (p : A) : f (v p) = p.val.2.val :=
      congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨u p.val,p.property⟩)
    have hn (p : A) : (v p).2.val ≠ 0 := by
      rw [← outside_iff f hf,he]
      exact p.val.2.property
    rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous (fun p : A => f (radial p.val.1 (v p))) :=
      f.continuous.comp (radial_cont continuous_subtypeVal.fst hv hn)
    refine hc.congr ?_
    intro p
    change f (radial p.val.1 (v p)) = slide f hf p.val.1 p.val.2.val
    rw [← he,slide_in]
  · exact hu.continuousOn.congr fun p hp => fixed f hf hi p.1 hp

def motion (hi : HasInterior f) : C(I × Outside f,Outside f) :=
  ⟨fun p => ⟨_,slide_preserves f hf p.1 p.2⟩,(slide_cont f hf hi).subtype_mk _⟩

def retract (hi : HasInterior f) : C(Outside f,Shell f) :=
  ⟨fun x => ⟨_,slide_one f hf hi x⟩,
    ((slide_cont f hf hi).comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem retract_include (hi : HasInterior f) :
    (retract f hf hi).comp (includeShell f hi) = ContinuousMap.id (Shell f) :=
  ContinuousMap.ext fun x => Subtype.ext (fixed f hf hi 1 x.property)

/-- The full homotopy relative to the subspace outside the open tube. -/
def deformation (hi : HasInterior f) : ContinuousMap.HomotopyRel (ContinuousMap.id (Outside f))
    ((includeShell f hi).comp (retract f hf hi)) (range (includeShell f hi)) where
  toContinuousMap := motion f hf hi
  map_zero_left x := Subtype.ext (slide_zero f hf x.val)
  map_one_left _ := rfl
  prop' t := by
    rintro _ ⟨x,rfl⟩
    exact Subtype.ext (fixed f hf hi t x.property)

def equivalence (hi : HasInterior f) : ContinuousMap.HomotopyEquiv (Shell f) (Outside f) where
  toFun := includeShell f hi
  invFun := retract f hf hi
  left_inv := by rw [retract_include]
  right_inv := ⟨(deformation f hf hi).toHomotopy.symm⟩

end
end WildKnot.TubeLift.Collar
