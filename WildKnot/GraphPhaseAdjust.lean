module

public import WildKnot.Window

@[expose] public section

/-!
# Adjusting an angular coordinate near a placed knot

Extend the real correction along the knot, take the short branch of the
remaining angular error in a compact neighborhood, then extend again
with a uniform bound. The resulting change of angle is fixed for all
nearby curves.
-/

namespace WildKnot.Window
open Set Topology
noncomputable section

theorem adjust {K : Curves} {q : AngularAxis} {η : ℝ} (W : Window)
    (he : IsEmbedding K) (hq : AngularAxis.valid K q)
    (hk : W.Fits K η) (hη : η < 1/4) :
    ∃ (g : C(ℂ × ℝ,ℝ)) (B : ℝ) (V : Set (ℂ × ℝ)),
      (∀ x, ‖g x‖ ≤ B) ∧ IsOpen V ∧ range K ⊆ V ∧ V ⊆ W.U ∩ q.domain ∧
      ∀ x ∈ V, (W.place x).1 = q.angle x + (g x : Angle) := by
  obtain ⟨sq,fq,eq⟩ := hq
  obtain ⟨F,hF⟩ := ContinuousMap.exists_extension' (K.continuous.isClosedEmbedding he.injective) fq
  let d (x : ℂ × ℝ) := (W.place x).1 - q.angle x + (F x : Angle)
  have hd (x) (h : x ∈ W.U ∩ q.domain) : ContinuousAt d x :=
    (((W.continuous _ h.1).fst).sub (q.continuousAt h.2)).add
      (((AddCircle.continuous_mk' _).comp F.continuous).continuousAt)
  let T := {y | y ∈ W.U ∩ q.domain ∧ ‖d y‖ < 1/2}
  have hv : range K ⊆ interior T := by
    rintro _ ⟨x,rfl⟩
    have hm : K x ∈ W.U ∩ q.domain := ⟨(hk x).1,sq (mem_range_self _)⟩
    have hn : ‖d (K x)‖ < 1/2 := by
      have key : F (K x) = fq x := congrFun hF x
      unfold d
      rw [key,eq,← sub_sub,sub_add_cancel,← dist_eq_norm]
      exact (hk x).2.trans (hη.trans (by norm_num))
    rw [mem_interior_iff_mem_nhds]
    exact ((W.isOpen.inter q.isOpen).eventually_mem hm).and
      ((hd _ hm).norm.tendsto.eventually (gt_mem_nhds hn))
  obtain ⟨s,hs,hu⟩ := BallFamily.refine isOpen_interior hv
  have H : s.outer ⊆ T := hu.trans interior_subset
  have hc : Continuous (fun y : s.outer => diff (d y)) := by
    rw [continuous_iff_continuousAt]
    intro y
    exact (diff_cont (H y.property).2).comp_of_eq
      ((hd _ (H y.property).1).comp continuousAt_subtypeVal) rfl
  let v : C(s.outer,ℝ) := ⟨fun y => diff (d y) - F y,
    hc.sub (F.continuous.comp continuous_subtypeVal)⟩
  obtain ⟨u,hu⟩ := v.exists_restrict_eq s.compact.isClosed
  obtain ⟨b,hb⟩ := s.compact.exists_bound_of_continuousOn u.continuous.continuousOn
  let B := max b 0
  have hB : 0 ≤ B := le_max_right _ _
  let g : C(ℂ × ℝ,ℝ) := ⟨fun x => max (-B) (min B (u x)),by fun_prop⟩
  refine ⟨g,B,s.inner,fun x => ?_,s.isOpen,hs,fun _ h => (H (s.inside h)).1,fun x hx => ?_⟩
  · rw [Real.norm_eq_abs,abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  · have hm := s.inside hx
    have he : u x = diff (d x) - F x := DFunLike.congr_fun hu ⟨x,hm⟩
    have hz : |u x| ≤ B := (hb x hm).trans (le_max_left _ _)
    change _ = _ + ((max (-B) (min B (u x)) : ℝ) : Angle)
    rw [min_eq_right (abs_le.mp hz).2,max_eq_right (abs_le.mp hz).1,he,
      AddCircle.coe_sub,diff_coe]
    unfold d
    abel

end
end WildKnot.Window
