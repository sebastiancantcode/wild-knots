module

public import Product.MLoops

@[expose] public section

namespace WildKnot.Multiplicity
open PathBar Energy Topology Set unitInterval Metric
noncomputable section

variable {L : Curves}
  (p : C(↥(domain L AngularAxis.standard),Target))
  (hp : ∀ x, (p x).1 = AngularAxis.standard.angle x.val)

include hp

theorem spin (y : ↥(domain L AngularAxis.standard))
    (hy : ∀ z : Circle, (L z).2 < y.val.2) :
    ∃ b : Path y y, ∀ t : I, (p (b t)).1 = (p y).1 + (t.val : Angle) := by
  let u (t : I) := Placement.param.symm ((p y).1 + (t.val : Angle))
  let z (t : I) := (‖y.val.1‖ : ℂ) * (u t).val
  have hn : y.val.1 ≠ 0 := y.property.1
  have hz t : z t ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)) (Circle.coe_ne_zero _)
  have hm t : (z t,y.val.2) ∈ domain L AngularAxis.standard := by
    refine ⟨hz _,?_⟩
    rintro ⟨s,hs⟩
    have e : (L s).2 = y.val.2 := (show (L s).2 = (z t,y.val.2).2 from congrArg Prod.snd hs)
    exact (hy s).ne e
  have hu (t : I) (ht : (t.val : Angle) = 0) : z t = y.val.1 := by
    unfold z u
    rw [ht,add_zero,hp]
    change (‖y.val.1‖ : ℂ) *
      (Placement.param.symm (Placement.param (AngularAxis.direction y.val.1))).val = _
    rw [Homeomorph.symm_apply_apply,AngularAxis.dir_eq hn]
    exact Standard.recover_phase _ _
  let b : Path y y :=
    { toFun := fun t => ⟨_,hm t⟩
      continuous_toFun := by unfold z u; fun_prop
      source' := Subtype.ext (Prod.ext (hu 0 (AddCircle.coe_zero _)) rfl)
      target' := Subtype.ext (Prod.ext (hu 1 (AddCircle.coe_period _)) rfl) }
  refine ⟨b,fun t => ?_⟩
  rw [hp (b t)]
  change Placement.param (AngularAxis.direction (z t)) = _
  rw [AngularAxis.dir_eq (hz t),
    Standard.phase_unique (norm_pos_iff.mpr hn) (u t) (hz t) rfl]
  exact Placement.param.apply_symm_apply _

theorem reach (hL : IsEmbedding L) (x : ↥(domain L AngularAxis.standard)) :
    ∃ (y : ↥(domain L AngularAxis.standard)) (a : Path x y),
      (∀ t, dist (p (a t)).1 (p x).1 < 1/2) ∧ ∀ z : Circle, (L z).2 < y.val.2 := by
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn (univ_nonempty (α := Circle))
    L.continuous.snd.continuousOn
  let M := (L w).2 + 1
  have hM (z : Circle) : (L z).2 < M :=
    lt_of_le_of_lt (hw (mem_univ z)) (lt_add_one _)
  let f := fun z : ℂ => Placement.param (AngularAxis.direction z)
  have hn : x.val.1 ≠ 0 := x.property.1
  have hc : ContinuousAt f x.val.1 :=
    Placement.param.continuous.continuousAt.comp (AngularAxis.dir_cont hn)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (continuousAt_id.eventually_ne hn)
      (hc (ball_mem_nhds (f x.val.1) (by norm_num : (0:ℝ) < 1/2))))
  let S : Set (ℂ × ℝ) := Prod.fst ⁻¹' ball x.val.1 δ
  have hs : IsOpen S := isOpen_ball.preimage continuous_fst
  have hv : Convex ℝ S := by
    intro i hi j hj a b ha he h
    exact convex_ball x.val.1 δ hi hj ha he h
  have hx : x.val ∈ S \ range L := ⟨mem_ball_self hδ,x.property.2⟩
  have hy : (x.val.1,M) ∈ S \ range L := by
    refine ⟨mem_ball_self hδ,?_⟩
    rintro ⟨z,hz⟩
    exact (hM z).ne (congrArg Prod.snd hz)
  let y : ↥(domain L AngularAxis.standard) := ⟨(x.val.1,M),hn,hy.2⟩
  obtain ⟨a,ha⟩ := PathAvoid.convex_join hL hs hv hx hy
  have hm t : a t ∈ domain L AngularAxis.standard := ⟨(hb (ha t).1).1,(ha t).2⟩
  let a' : Path x y :=
    { toFun := fun t => ⟨a t,hm t⟩
      continuous_toFun := a.continuous.subtype_mk _
      source' := Subtype.ext a.source
      target' := Subtype.ext a.target }
  refine ⟨y,a',fun t => ?_,hM⟩
  rw [hp,hp]
  exact (hb (ha t).1).2

omit hp in
theorem standard_loops (hL : IsEmbedding L) (p : C(↥(domain L AngularAxis.standard),Target))
    (hp : ∀ x, (p x).1 = AngularAxis.standard.angle x.val) : LoopsBound p := by
  refine ⟨1/2,by norm_num,fun x => ?_⟩
  obtain ⟨y,a,ha,hy⟩ := reach p hp hL x
  obtain ⟨b,hb⟩ := spin p hp y hy
  exact based_loop p a ha b hb

end
end WildKnot.Multiplicity
