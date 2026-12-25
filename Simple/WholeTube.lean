module

public import WildKnot.GraphPhaseAdjust
public import WildKnot.PathBarDomain

@[expose] public section

/-!
# Coordinates on an entire closed tube

Shrink the transverse disks until a single real correction matches the
two angular coordinates on the resulting solid torus. The inverse chart
then supplies a window, continuous up to its boundary. Each transverse
disk meets the core and has constant corrected angle.
-/

namespace WildKnot.Simple
open Topology Set Standard TubeLift
noncomputable section

namespace Whole

variable (s : Stage)

open scoped Classical in
def coords (y : ℂ × ℝ) : Solid :=
  if h : y ∈ range s.chart then s.emb.toHomeomorph.symm ⟨y,h⟩ else axis 0

@[simp] theorem coords_chart (p : Solid) : coords s (s.chart p) = p := by
  rw [coords,dite_eq_left (mem_range_self _),IsEmbedding.toHomeomorph_symm_apply]

theorem chart_coords {y : ℂ × ℝ} (h : y ∈ range s.chart) : s.chart (coords s y) = y := by
  obtain ⟨p,rfl⟩ := h
  rw [coords_chart]

theorem coords_cont : ContinuousOn (coords s) (range s.chart) := by
  apply s.emb.isInducing.continuousOn_iff.mpr
  exact continuousOn_id.congr (fun _ h => chart_coords s h)

theorem coords_inj : InjOn (coords s) (range s.chart) := by
  intro x hx y hy he
  exact (chart_coords s hx).symm.trans ((congrArg s.chart he).trans (chart_coords s hy))

def window : Window where
  U := interior (range s.chart)
  isOpen := isOpen_interior
  place := coords s
  continuous := fun _ hy => (coords_cont s).continuousAt (mem_interior_iff_mem_nhds.mp hy)
  injective := (coords_inj s).mono interior_subset
  inside := by
    intro x hx
    obtain ⟨p,rfl⟩ := interior_subset hx
    rw [coords_chart]
    have h := (s.chart_mem_interior p).mp hx
    change dist p.2.val (0 : ℂ) < 1 at h
    rwa [dist_zero_right] at h

@[simp] theorem place_chart (p : Solid) : (window s).place (s.chart p) = p :=
  coords_chart _ _

variable {K : Curves} (e : ∀ x, K x = s.chart (axis (Placement.param x)))

include e in
theorem fits (η : ℝ) (hη : 0 < η) : (window s).Fits K η := by
  intro x
  rw [e,place_chart]
  exact ⟨(s.chart_mem_interior _).mpr (by simp [axis]), by simpa [axis] using hη⟩

include e in
theorem thin {V : Set (ℂ × ℝ)} (ho : IsOpen V) (hk : range K ⊆ V) :
    ∃ t : Stage, (∀ x, K x = t.chart (axis (Placement.param x))) ∧
      range t.chart ⊆ V ∧ ∀ p, ((window s).place (t.chart p)).1 = p.1 := by
  have hw : (univ : Set Angle) ×ˢ ({Standard.center} : Set Disk) ⊆ s.chart ⁻¹' V := by
    rintro ⟨a,z⟩ ⟨_,hz⟩
    change z = Standard.center at hz
    subst z
    apply hk
    refine ⟨Placement.param.symm a,?_⟩
    rw [e,Placement.param.apply_symm_apply]
    rfl
  obtain ⟨U,O,_,hop,ha,hz,hsub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (ho.preimage s.chart.continuous) hw
  obtain ⟨δ,hd,hdo⟩ := Metric.mem_nhds_iff.mp
    (hop.mem_nhds (hz (Set.mem_singleton Standard.center)))
  obtain ⟨a,hsmall⟩ := Scale.small hd
  let t : Stage := ⟨s.chart.comp a.map,s.emb.comp a.embedding,s.degree⟩
  refine ⟨t,fun x => ?_,?_,fun p => ?_⟩
  · change K x = s.chart (a.map (axis (Placement.param x)))
    rw [e, show a.map (axis (Placement.param x)) = axis (Placement.param x) from
      Prod.ext rfl a.fix]
  · rintro _ ⟨p,rfl⟩
    exact hsub (show a.map p ∈ U ×ˢ O from ⟨ha (mem_univ _),hdo (hsmall _)⟩)
  · change ((window s).place (s.chart (a.map p))).1 = p.1
    rw [place_chart]
    rfl

include e in
theorem rooms (θ : ℂ × ℝ → Angle) (hθ : ∀ x ∈ range s.chart, ((window s).place x).1 = θ x) :
    ∀ x ∈ range s.chart, ∃ C ⊆ range s.chart, x ∈ C ∧ IsPathConnected C ∧
      (C ∩ range K).Nonempty ∧ ∀ y ∈ C, dist (θ y) (θ x) ≤ 1/8 := by
  rintro _ ⟨⟨a,z⟩,rfl⟩
  let d : Disk → ℂ × ℝ := fun w => s.chart (a,w)
  have hc : Continuous d := s.chart.continuous.comp (continuous_const.prodMk continuous_id)
  have sub : range d ⊆ range s.chart := by
    rintro _ ⟨w,rfl⟩
    exact mem_range_self (a,w)
  let : PathConnectedSpace Disk := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0 : ℂ) 1).isPathConnected (Metric.nonempty_closedBall.mpr zero_le_one))
  refine ⟨range d,sub,⟨z,rfl⟩,isPathConnected_range hc,
    ⟨d Standard.center,mem_range_self _,Placement.param.symm a,?_⟩,?_⟩
  · rw [e,Placement.param.apply_symm_apply]
    rfl
  · rintro _ ⟨w,rfl⟩
    change dist (θ (s.chart (a,w))) (θ (s.chart (a,z))) ≤ 1/8
    rw [← hθ _ (mem_range_self _),← hθ _ (mem_range_self _),place_chart,place_chart,dist_self]
    norm_num

end Whole

open Whole

/-- A single closed solid torus, with a fixed gauge, works at every exponent. -/
theorem wholeTube (s : TubeLift.Stage) {K : Curves} {q : AngularAxis}
    (e : ∀ x, K x = s.chart (TubeLift.axis (Placement.param x)))
    (hq : AngularAxis.valid K q) :
    ∃ (W : Window) (H : Set (ℂ × ℝ)) (g : C(ℂ × ℝ,ℝ)) (B : ℝ),
      (∀ η : ℝ, 0 < η → W.Fits K η) ∧
      (range K ⊆ interior H) ∧ H ⊆ q.domain ∧
      (∀ x, ‖g x‖ ≤ B) ∧
      (∀ x ∈ H, (W.place x).1 = q.angle x + (g x : Angle)) ∧
      (∀ x ∈ H, ∃ C ⊆ H, x ∈ C ∧ IsPathConnected C ∧ (C ∩ range K).Nonempty ∧
        ∀ y ∈ C, dist (q.angle y + (g y : Angle)) (q.angle x + (g x : Angle)) ≤ 1/8) ∧
      IsCompact H ∧ ContinuousOn W.place H ∧ Set.InjOn W.place H ∧ W.place '' H = Set.univ := by
  have he : IsEmbedding K := by
    apply IsClosedEmbedding.isEmbedding
    apply K.continuous.isClosedEmbedding
    intro x y h
    rw [e,e] at h
    exact Placement.param.injective (axis_emb.injective (s.emb.injective h))
  obtain ⟨g,B,V,hb,ho,hk,hv,ha⟩ :=
    (window s).adjust he hq (fits s e (1/8) (by norm_num)) (by norm_num)
  obtain ⟨t,et,ht,hc⟩ := thin s e ho hk
  have angle (x) (hx : x ∈ range t.chart) :
      ((window t).place x).1 = q.angle x + (g x : Angle) := by
    rw [← ha x (ht hx)]
    obtain ⟨p,rfl⟩ := hx
    rw [place_chart,hc]
  refine ⟨window t,range t.chart,g,B,fits t et,?_,ht.trans (hv.trans inter_subset_right),hb,
    angle,rooms t et _ angle,isCompact_range t.chart.continuous,coords_cont t,coords_inj t,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (fits t et 1 zero_lt_one x).1
  · exact eq_univ_of_forall fun p => ⟨_,mem_range_self p,place_chart t p⟩

end
end WildKnot.Simple
