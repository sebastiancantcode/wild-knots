module

public import WildKnot.TubeLiftPatternLayerCyclic
public import WildKnot.PathBarDomain

@[expose] public section

/-!
# Open neighborhoods of the layers

The inserted tube stays within radius 27/50 in the parent. Use radius
3/4 as the closed cut and radius 7/8 as the central torus of the open
overlap. All radii are measured in the coordinates of the local stage.
-/

namespace WildKnot.TubeLift.Collar
open Framing Topology Set
noncomputable section

def atRadius (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) : C(Boundary,Solid) where
  toFun x := (x.val.1,⟨r • x.val.2.val,by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg hr.1,x.property,mul_one]
    exact hr.2⟩)
  continuous_toFun := by fun_prop

theorem norm_atRadius (r : ℝ) (hr : 0 ≤ r ∧ r ≤ 1) (x : Boundary) :
    ‖(atRadius r hr x).2.val‖ = r := by
  change ‖r • x.val.2.val‖ = _
  rw [norm_smul,Real.norm_of_nonneg hr.1,x.property,mul_one]

def middle := atRadius (7/8) (by constructor <;> norm_num)

theorem norm_middle (x : Boundary) : ‖(middle x).2.val‖ = 7/8 := norm_atRadius _ _ _

def closedCore (s : Stage) : Set (ℂ × ℝ) :=
  s.chart '' {p : Solid | ‖p.2.val‖ ≤ 3/4}

def band (s : Stage) := interior (range s.chart) \ closedCore s

def openLayer (s t : Stage) := interior (range s.chart) \ closedCore t

def Tucked (s t : Stage) : Prop := range t.chart ⊆ closedCore s

variable (s t : Stage)

theorem closed_core : IsClosed (closedCore s) := by
  have h : Continuous (fun p : Solid => ‖p.2.val‖) :=
    (continuous_subtypeVal.comp continuous_snd).norm
  exact (((isClosed_le h continuous_const).isCompact).image s.chart.continuous).isClosed

theorem open_layer : IsOpen (openLayer s t) :=
  isOpen_interior.sdiff (closed_core t)

theorem open_band : IsOpen (band s) := open_layer s s

theorem in_core (v : Solid) : s.chart v ∈ closedCore s ↔ ‖v.2.val‖ ≤ 3/4 := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact s.emb.injective h ▸ hw
  · exact fun h => ⟨v,h,rfl⟩

theorem in_chart (v : Solid) :
    s.chart v ∈ interior (range s.chart) ↔ ‖v.2.val‖ < 1 :=
  interior_iff s.chart v s.chart_mem_interior

theorem in_band (v : Solid) :
    s.chart v ∈ band s ↔ 3/4 < ‖v.2.val‖ ∧ ‖v.2.val‖ < 1 := by
  rw [band,mem_sdiff,in_chart,in_core,not_le,and_comm]

theorem core_inside : closedCore s ⊆ interior (range s.chart) := by
  rintro _ ⟨v,hv,rfl⟩
  exact (in_chart _ _).mpr (lt_of_le_of_lt hv (by norm_num))

theorem core_subset : closedCore s ⊆ range s.chart := (core_inside s).trans interior_subset

variable {s t}

theorem tucked_of_insert {r : ℕ} {τ : Framing} {a b : Scale}
    (he : t.chart = s.chart.comp (Clasp.tube.insert r τ a b)) : Tucked s t := by
  rintro _ ⟨p,rfl⟩
  rw [he,ContinuousMap.comp_apply,in_core]
  let v := a.map (τ.change p)
  change ‖(b.g (Clasp.tube.lift r v).2).val‖ ≤ 3/4
  rw [Clasp.Radial.scale,norm_smul,Real.norm_of_nonneg (Clasp.Radial.positive b).le]
  apply le_trans (mul_le_of_le_one_left (norm_nonneg _) (Clasp.Radial.small b).le)
  exact (Clasp.inside (Lift.cover r v)).trans (by norm_num)

theorem tucked_step {r : ℕ} {τ : ℕ → Framing}
    (h : step Clasp.tube τ r s t) : Tucked s t := by
  obtain ⟨_,_,_,_,he⟩ := h
  exact tucked_of_insert he

theorem Tucked.inside (h : Tucked s t) : range t.chart ⊆ interior (range s.chart) :=
  Set.Subset.trans h (core_inside s)

theorem Tucked.overlap (h : Tucked s t) :
    openLayer s t ∩ interior (range t.chart) = band t := by
  ext x
  constructor
  · exact fun hx => ⟨hx.2,hx.1.2⟩
  · exact fun hx => ⟨⟨h.inside (interior_subset hx.1),hx.2⟩,hx.1⟩

theorem Tucked.cover (h : Tucked s t) :
    openLayer s t ∪ interior (range t.chart) = interior (range s.chart) := by
  ext x
  constructor
  · rintro (hx | hx)
    · exact hx.1
    · exact h.inside (interior_subset hx)
  · intro hx
    by_cases ht : x ∈ closedCore t
    · exact Or.inr (core_inside t ht)
    exact Or.inl ⟨hx,ht⟩

end
end WildKnot.TubeLift.Collar
