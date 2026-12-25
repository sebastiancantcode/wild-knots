module

public import WildKnot.TubeLiftPatternCollar

@[expose] public section

/-!
# The closed layer between successive stages

The ambient layer includes both boundary tori. Passing to coordinates in
the parent chart identifies it with the shell of the insertion. Pushing
the punctured insertion out to its boundary gives the equivalence with
the complement of its core.
-/

namespace WildKnot.TubeLift.Collar
open Standard Framing Topology Set
noncomputable section

def layer (s t : Stage) := range s.chart \ interior (range t.chart)

variable {s t : Stage} {f : C(Solid,Solid)}

theorem in_child (he : t.chart = s.chart.comp f) (ht : HasInterior t.chart)
    (hf : HasInterior f) (x : Solid) :
    s.chart x ∈ interior (range t.chart) ↔ x ∈ interior (range f) := by
  have h (v : Solid) : t.chart v = s.chart (f v) := by rw [he]; rfl
  constructor
  · intro hx
    obtain ⟨v,hv⟩ := interior_subset hx
    have hx' : f v = x := s.emb.injective ((h v).symm.trans hv)
    rw [← hx',hf,← ht,hv]
    exact hx
  · intro hx
    obtain ⟨v,rfl⟩ := interior_subset hx
    rw [← h,ht,← hf]
    exact hx

def read (s t : Stage) : C(↥(layer s t),Solid) :=
  ⟨fun x => s.emb.toHomeomorph.symm ⟨x.val,x.property.1⟩,
    s.emb.toHomeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)⟩

@[simp] theorem chart_read (x : layer s t) : s.chart (read s t x) = x.val :=
  congrArg Subtype.val (s.emb.toHomeomorph.apply_symm_apply ⟨x.val,x.property.1⟩)

theorem read_eq (x : layer s t) (v : Solid) (h : x.val = s.chart v) : read s t x = v :=
  s.emb.injective ((chart_read x).trans h)

def rechart (he : t.chart = s.chart.comp f) (ht : HasInterior t.chart)
    (hf : HasInterior f) : ↥(layer s t) ≃ₜ Shell f where
  toFun x := ⟨read s t x, fun h => x.property.2 (by
    rw [← chart_read x]
    exact (in_child he ht hf _).mpr h)⟩
  invFun x := ⟨s.chart x.val,mem_range_self _,fun h =>
    x.property ((in_child he ht hf _).mp h)⟩
  left_inv x := Subtype.ext (chart_read x)
  right_inv x := Subtype.ext (s.emb.toHomeomorph_symm_apply x.val)
  continuous_toFun := (read s t).continuous.subtype_mk _
  continuous_invFun := (s.chart.continuous.comp continuous_subtypeVal).subtype_mk _

def layerEquiv (he : t.chart = s.chart.comp f) (ht : HasInterior t.chart)
    (hem : IsEmbedding f) (hf : HasInterior f) :
    ContinuousMap.HomotopyEquiv (layer s t) (Outside f) :=
  (rechart he ht hf).toHomotopyEquiv.trans (equivalence f hem hf)

theorem layerEquiv_val (he : t.chart = s.chart.comp f) (ht : HasInterior t.chart)
    (hem : IsEmbedding f) (hf : HasInterior f) (x : layer s t) :
    ((layerEquiv he ht hem hf).toFun x).val = read s t x := rfl

/-- Inner wall in the ambient three-space. -/
def innerWall (he : t.chart = s.chart.comp f) (ht : HasInterior t.chart) :
    C(Boundary,↥(layer s t)) := by
  refine ⟨fun x => ⟨t.chart x.val,?_,?_⟩,(t.chart.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  · exact ⟨f x.val,by rw [he]; rfl⟩
  · rw [interior_iff _ _ ht,x.property]
    exact lt_irrefl _

/-- Outer wall in the ambient three-space. -/
def outerWall (he : t.chart = s.chart.comp f) (hi : ∀ v, dist (f v).2 center < 1) :
    C(Boundary,↥(layer s t)) := by
  refine ⟨fun x => ⟨s.chart x.val,mem_range_self _,?_⟩,
    (s.chart.continuous.comp continuous_subtypeVal).subtype_mk _⟩
  intro h
  obtain ⟨v,hv⟩ := interior_subset h
  have h' : f v = x.val := s.emb.injective (by rw [he] at hv; exact hv)
  have hx := hi v
  rw [h'] at hx
  change dist x.val.2.val (0:ℂ) < 1 at hx
  rw [dist_zero_right,x.property] at hx
  exact lt_irrefl _ hx

theorem layerEquiv_inner (he : t.chart = s.chart.comp f) (ht : HasInterior t.chart)
    (hem : IsEmbedding f) (hf : HasInterior f) (x : Boundary) :
    (layerEquiv he ht hem hf).toFun (innerWall he ht x) = inclusion f hem x := by
  refine Subtype.ext (read_eq _ (f x.val) ?_)
  change t.chart x.val = _
  rw [he]
  rfl

theorem layerEquiv_outer (he : t.chart = s.chart.comp f) (ht : HasInterior t.chart)
    (hem : IsEmbedding f) (hf : HasInterior f) (hi : ∀ v, dist (f v).2 center < 1)
    (x : Boundary) :
    ((layerEquiv he ht hem hf).toFun (outerWall he hi x)).val = x.val :=
  read_eq _ _ rfl

end
end WildKnot.TubeLift.Collar
