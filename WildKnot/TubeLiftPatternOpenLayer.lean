module

public import WildKnot.TubeLiftPatternSqueeze

@[expose] public section

/-!
# Comparison of the open and closed layers

Push the inner band outwards to the child's boundary and press the outer
boundary inwards to the middle of the parent's band. The first operation
fixes the closed layer. The second is an embedding on the whole layer.
The two operations taken together give the required homotopies.
-/

namespace WildKnot.TubeLift.Collar
open Framing Topology Set unitInterval
noncomputable section

variable {s t : Stage}

theorem layer_in : layer s t ⊆ range s.chart := fun _ hx => hx.1
theorem open_in : openLayer s t ⊆ range s.chart := fun _ hx => interior_subset hx.1

theorem avoids_axis (x : openLayer s t) : x.val ∉ range (t.chart.comp axis) := by
  rintro ⟨u,hu⟩
  apply x.property.2
  rw [← hu,ContinuousMap.comp_apply,in_core]
  change ‖(0:ℂ)‖ ≤ 3/4
  norm_num

def asOutside (x : openLayer s t) : Outside t.chart := ⟨x.val,avoids_axis x⟩

theorem slide_open (h : Tucked s t) (u : I) (x : openLayer s t) :
    slide t.chart t.emb u x.val ∈ openLayer s t := by
  by_cases hx : x.val ∈ range t.chart
  · obtain ⟨v,hv⟩ := hx
    have ha := x.property.2
    rw [← hv,in_core,not_le] at ha
    rw [← hv,slide_in]
    refine ⟨h.inside (mem_range_self _),?_⟩
    rw [in_core,not_le]
    change 3/4 < ‖factor u v.2 • v.2.val‖
    have hn : v.2.val ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans ha)
    rw [length hn]
    linarith [mul_le_of_le_one_right u.property.1 (Standard.norm_le v.2)]
  rw [slide_out _ _ _ hx]
  exact x.property

def pushMotion (h : Tucked s t) : C(I × ↥(openLayer s t),↥(openLayer s t)) where
  toFun p := ⟨_,slide_open h p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (slide_cont t.chart t.emb t.chart_mem_interior).comp
      (continuous_fst.prodMk (show Continuous (fun p : I × ↥(openLayer s t) =>
        asOutside p.2) from (continuous_subtypeVal.comp continuous_snd).subtype_mk _))

@[simp] theorem push_zero (h : Tucked s t) (x : openLayer s t) : pushMotion h (0,x) = x :=
  Subtype.ext (slide_zero t.chart t.emb _)

def ontoClosed (h : Tucked s t) : C(↥(openLayer s t),↥(layer s t)) where
  toFun x := ⟨(pushMotion h (1,x)).val,open_in (pushMotion h (1,x)).property,
    slide_one t.chart t.emb t.chart_mem_interior (asOutside x)⟩
  continuous_toFun := by fun_prop

theorem press_closed (h : Tucked s t) (u : I) (x : layer s t) :
    press layer_in (u,x) ∈ layer s t :=
  ⟨mem_range_self _,press_avoids layer_in (interior_subset.trans h) u x x.property.2⟩

theorem press_open (h : Tucked s t) (u : I) (x : openLayer s t) :
    press open_in (u,x) ∈ openLayer s t := by
  refine ⟨(in_chart s (squeeze (u,unpack s open_in x))).mpr ?_,
    press_avoids open_in ((core_subset t).trans h) u x x.property.2⟩
  apply squeeze_inside
  rw [← in_chart,chart_unpack]
  exact x.property.1

def intoOpen (h : Tucked s t) : C(↥(layer s t),↥(openLayer s t)) where
  toFun x := ⟨press layer_in (1,x),(in_chart s _).mpr (squeeze_one (unpack s layer_in x)),
    fun ha => (press_closed h 1 x).2 (core_inside t ha)⟩
  continuous_toFun := by fun_prop

theorem layer_compact (s t : Stage) : IsCompact (layer s t) :=
  (isCompact_range s.chart.continuous).inter_right isOpen_interior.isClosed_compl

theorem intoOpen_emb (h : Tucked s t) : IsEmbedding (intoOpen h) := by
  let : CompactSpace ↥(layer s t) := isCompact_iff_compactSpace.mp (layer_compact s t)
  exact ((intoOpen h).continuous.isClosedEmbedding (fun _ _ e =>
    press_injective layer_in 1 (congrArg Subtype.val e))).isEmbedding

theorem closed_after_open (h : Tucked s t) (x : layer s t) :
    (ontoClosed h (intoOpen h x)).val = press layer_in (1,x) :=
  fixed t.chart t.emb t.chart_mem_interior _ (press_closed h 1 x).2

def homClosed (h : Tucked s t) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(layer s t)) ((ontoClosed h).comp (intoOpen h)) where
  toFun p := ⟨_,press_closed h p.1 p.2⟩
  continuous_toFun := (press layer_in).continuous.subtype_mk _
  map_zero_left x := Subtype.ext (press_zero _ x)
  map_one_left x := Subtype.ext (closed_after_open h x).symm

theorem open_after_closed (h : Tucked s t) (x : openLayer s t) :
    (intoOpen h (ontoClosed h x)).val = press open_in (1,pushMotion h (1,x)) := by
  have hh : unpack s open_in (pushMotion h (1,x)) = unpack s layer_in (ontoClosed h x) := by
    apply s.emb.injective
    rw [chart_unpack,chart_unpack]
    rfl
  change s.chart (squeeze (1,unpack s layer_in (ontoClosed h x))) =
    s.chart (squeeze (1,unpack s open_in (pushMotion h (1,x))))
  rw [hh]

def homOpen (h : Tucked s t) :
    ContinuousMap.Homotopy (ContinuousMap.id ↥(openLayer s t))
      ((intoOpen h).comp (ontoClosed h)) where
  toFun p := ⟨_,press_open h p.1 (pushMotion h p)⟩
  continuous_toFun := ((press open_in).continuous.comp
    (continuous_fst.prodMk (pushMotion h).continuous)).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    change press open_in (0,pushMotion h (0,x)) = _
    rw [push_zero,press_zero]
    rfl
  map_one_left x := Subtype.ext (open_after_closed h x).symm

def openEquiv (h : Tucked s t) : ContinuousMap.HomotopyEquiv (openLayer s t) (layer s t) where
  toFun := ontoClosed h
  invFun := intoOpen h
  left_inv := ⟨(homOpen h).symm⟩
  right_inv := ⟨(homClosed h).symm⟩

end
end WildKnot.TubeLift.Collar
