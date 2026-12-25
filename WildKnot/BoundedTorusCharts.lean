module

public import WildKnot.BoundedTorusCover
public import WildKnot.Window

@[expose] public section

/-!
# Small balls on tori and collars

For arcs shorter than half a turn the short segment joining two points
is independent of the arc chosen. Use this fact in product coordinates
to contract balls and to join points in any overlap. Total boundedness
supplies a finite cover. Uniform continuity of the longitudinal phase
allows the same balls to carry bounded lifts.
-/

namespace WildKnot.Energy
open Set unitInterval Metric
noncomputable section

/-- A common interpolation for all sufficiently small balls. -/
structure Segments (X : Type) [PseudoMetricSpace X] where
  seg : X → X → I → X
  left : ∀ x y, seg x y 0 = x
  right : ∀ x y, seg x y 1 = y
  cont : ∀ x y, dist y x < 1/2 → ∀ t, ContinuousAt
    (fun p : I × X => seg x p.2 p.1) (t,y)
  stay : ∀ {c : X} {r : ℝ}, r ≤ 1/4 → ∀ {x y}, dist x c < r → dist y c < r →
    ∀ t, dist (seg x y t) c < r

namespace Segments
variable {X Z : Type} [PseudoMetricSpace X] [PseudoMetricSpace Z]

def prod (S : Segments X) (T : Segments Z) : Segments (X × Z) where
  seg x y t := (S.seg x.1 y.1 t,T.seg x.2 y.2 t)
  left x y := Prod.ext (S.left _ _) (T.left _ _)
  right x y := Prod.ext (S.right _ _) (T.right _ _)
  cont := by
    intro x y h t
    rw [Prod.dist_eq,max_lt_iff] at h
    exact ((S.cont _ _ h.1 t).comp_of_eq
      (continuousAt_fst.prodMk continuousAt_snd.fst) rfl).prodMk
      ((T.cont _ _ h.2 t).comp_of_eq (continuousAt_fst.prodMk continuousAt_snd.snd) rfl)
  stay := by
    intro c r hr x y hx hy t
    rw [Prod.dist_eq,max_lt_iff] at hx hy ⊢
    exact ⟨S.stay hr hx.1 hy.1 t, T.stay hr hx.2 hy.2 t⟩

/-- Affine interpolation applies to intervals with either choice of
endpoints, as well as to disks. -/
def convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E}
    (h : Convex ℝ V) : Segments V where
  seg x y t := ⟨(1-t.val) • x.val + t.val • y.val,
    h x.property y.property (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)⟩
  left x y := Subtype.ext (by simp)
  right x y := Subtype.ext (by simp)
  cont := by
    intro x y _ t
    apply Continuous.continuousAt
    fun_prop
  stay := by
    intro c r _ x y hx hy t
    exact convex_ball c.val r (show x.val ∈ ball c.val r from hx)
      (show y.val ∈ ball c.val r from hy)
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

open Window

private theorem short_diff {c x y : Angle} {r : ℝ} (hr : r ≤ 1/4)
    (hx : dist x c < r) (hy : dist y c < r) :
    diff (y - x) = diff (y - c) - diff (x - c) := by
  have h : dist y x < 1/2 := (dist_triangle_right _ _ c).trans_lt (by linarith)
  rw [dist_eq_norm,← diff_norm] at hx hy h
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := -1/2) _ _).mp
  · rw [AddCircle.coe_sub,diff_coe,diff_coe,diff_coe]
    abel
  · constructor <;> linarith [abs_lt.mp h]
  · constructor <;> linarith [abs_lt.mp hx,abs_lt.mp hy]

def circle : Segments Angle where
  seg x y t := x + ((t.val * diff (y - x) : ℝ) : Angle)
  left x y := by simp
  right x y := by simp [diff_coe]
  cont := by
    intro x y h t
    rw [dist_eq_norm] at h
    exact continuousAt_const.add ((AddCircle.continuous_mk' _).continuousAt.comp
      ((continuousAt_subtypeVal.comp continuousAt_fst).mul
        ((diff_cont h).comp_of_eq (continuousAt_snd.sub continuousAt_const) rfl)))
  stay := by
    intro c r hr x y hx hy t
    let u := (1-t.val) * diff (x-c) + t.val * diff (y-c)
    have hu : |u| < r := by
      rw [dist_eq_norm,← diff_norm] at hx hy
      have hm : u ∈ ball (0:ℝ) r := convex_ball (0:ℝ) r
        (show diff (x-c) ∈ ball (0:ℝ) r by simpa [Real.dist_eq] using hx)
        (show diff (y-c) ∈ ball (0:ℝ) r by simpa [Real.dist_eq] using hy)
        (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
      simpa [Real.dist_eq] using hm
    have he : x + ((t.val * diff (y-x) : ℝ) : Angle) - c = (u : Angle) := by
      rw [show u = diff (x-c) + t.val * diff (y-x) by
        rw [short_diff hr hx hy]
        unfold u
        ring,AddCircle.coe_add,diff_coe]
      abel
    rw [dist_eq_norm,he,(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by
      rw [abs_one]
      linarith)]
    exact hu

def torus : Segments Target := circle.prod circle

variable {Y : Type} [TopologicalSpace Y] (S : Segments X) (e : Y ≃ₜ X)
  {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/4)

include S hr hr' in
/-- Contract a coordinate ball by interpolation to its center. -/
theorem contract (x : X) : ContractibleSpace (e ⁻¹' ball x r) := by
  let U := e ⁻¹' ball x r
  have h0 : dist x x < r := mem_ball_self hr
  let b : U := ⟨e.symm x,show e (e.symm x) ∈ ball x r by rw [e.apply_symm_apply]; exact h0⟩
  let f (p : I × U) := S.seg x (e p.2.val) p.1
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hp : dist (e p.2.val) x < r := p.2.property
    exact (S.cont x (e p.2.val) (by linarith) p.1).comp_of_eq
      (continuousAt_fst.prodMk (e.continuous.continuousAt.comp
        (continuousAt_subtypeVal.comp continuousAt_snd))) rfl
  let H : (ContinuousMap.const U b).Homotopy (ContinuousMap.id U) := {
    toFun p := ⟨e.symm (f p), show e (e.symm (f p)) ∈ ball x r by
      rw [e.apply_symm_apply]
      exact S.stay hr' h0 p.2.property p.1⟩
    continuous_toFun := (e.symm.continuous.comp hf).subtype_mk _
    map_zero_left y := Subtype.ext (congrArg e.symm (S.left _ _))
    map_one_left y := Subtype.ext ((congrArg e.symm (S.right _ _)).trans
      (e.symm_apply_apply y.val)) }
  exact (contractible_iff_id_nullhomotopic U).mpr ⟨b,⟨H.symm⟩⟩

include S hr' in
/-- A path in the intersection is furnished by the same interpolation
in both balls, even across angular coordinate seams. -/
theorem connected (x y : X) :
    (e ⁻¹' ball x r) ∩ (e ⁻¹' ball y r) = ∅ ∨
    IsPathConnected ((e ⁻¹' ball x r) ∩ (e ⁻¹' ball y r)) := by
  refine (eq_empty_or_nonempty _).imp_right ?_
  rintro ⟨a,ha⟩
  refine ⟨a,ha,fun b hb => ?_⟩
  have h : dist (e b) (e a) < 1/2 :=
    (dist_triangle_right _ _ x).trans_lt (by
      have ha' : dist (e a) x < r := ha.1
      have hb' : dist (e b) x < r := hb.1
      linarith)
  let p : Path a b := {
    toFun t := e.symm (S.seg (e a) (e b) t)
    continuous_toFun := e.symm.continuous.comp (continuous_iff_continuousAt.mpr fun t =>
      (S.cont (e a) (e b) h t).comp_of_eq (continuousAt_id.prodMk continuousAt_const) rfl)
    source' := by rw [S.left,e.symm_apply_apply]
    target' := by rw [S.right,e.symm_apply_apply] }
  refine ⟨p,fun t => ?_⟩
  change e (e.symm (S.seg (e a) (e b) t)) ∈ ball x r ∩ ball y r
  rw [e.apply_symm_apply]
  exact ⟨S.stay hr' ha.1 hb.1 t,S.stay hr' ha.2 hb.2 t⟩

/-- Pull back the cover by balls in the model. Only the first component
of the coefficient map requires uniform continuity in these coordinates. -/
def goodCover (p : C(Y,Target)) (hX : TotallyBounded (univ : Set X))
    (hc : UniformContinuous fun x => (p (e.symm x)).1) : GoodCover p := by
  let δ := (Metric.uniformContinuous_iff.mp hc (1/2) (by norm_num)).choose
  have hδ := (Metric.uniformContinuous_iff.mp hc (1/2) (by norm_num)).choose_spec.1
  have hd := (Metric.uniformContinuous_iff.mp hc (1/2) (by norm_num)).choose_spec.2
  let r := min δ (1/4)
  have hr : 0 < r := lt_min hδ (by norm_num)
  have hr' : r ≤ 1/4 := min_le_right _ _
  let F := (finite_approx_of_totallyBounded hX r hr).choose
  have hF : F.Finite := (finite_approx_of_totallyBounded hX r hr).choose_spec.2.1
  have hcover := (finite_approx_of_totallyBounded hX r hr).choose_spec.2.2
  let : Fintype F := hF.fintype
  let U (x : F) := e ⁻¹' ball x.val r
  let a (x : F) := (p (e.symm x.val)).1
  have short (x : F) (y : U x) : ‖(p y.val).1 - a x‖ < 1/2 := by
    rw [← dist_eq_norm]
    have h : dist (e y.val) x.val < δ :=
      (show dist (e y.val) x.val < r from y.property).trans_le (min_le_left _ _)
    simpa only [a,e.symm_apply_apply] using hd h
  let g (x : F) : C(↥(U x),ℝ) := ⟨fun y => diff ((p y.val).1 - a x) + diff (a x),
    continuous_iff_continuousAt.mpr fun y =>
      ((diff_cont (short x y)).comp_of_eq
        ((p.continuous.comp continuous_subtypeVal).fst.sub continuous_const).continuousAt
        rfl).add continuousAt_const⟩
  refine {
    J := F
    U := U
    isOpen := fun _ => isOpen_ball.preimage e.continuous
    cover := ?_
    simple := fun i => ?_
    overlap := fun i j => S.connected e hr' i.val j.val
    g := g
    lifts := ?_
    bound := ?_ }
  · intro y
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hcover (mem_univ (e y)))
    exact ⟨⟨i,hi⟩,hy⟩
  · have : ContractibleSpace (U i) := S.contract e hr hr' i.val
    infer_instance
  · intro i y
    change ((diff ((p y.val).1 - a i) + diff (a i) : ℝ) : Angle) = _
    rw [AddCircle.coe_add,diff_coe,diff_coe,sub_add_cancel]
  · refine ⟨1,zero_le_one,fun i x y => ?_⟩
    have h₁ := short i x
    have h₂ := short i y
    rw [← diff_norm] at h₁ h₂
    change diff ((p x.val).1 - a i) + diff (a i) -
      (diff ((p y.val).1 - a i) + diff (a i)) ≤ 1
    linarith [abs_lt.mp h₁,abs_lt.mp h₂]

end Segments

namespace GoodCover
variable {Y : Type} [TopologicalSpace Y] (p : C(Y,Target))

/-- Closed torus, with any continuous coefficient system. -/
def torus (e : Y ≃ₜ Target) : GoodCover p :=
  Segments.torus.goodCover e p isCompact_univ.totallyBounded
    (CompactSpace.uniformContinuous_of_continuous (p.continuous.comp e.symm.continuous).fst)

/-- The same argument also gives a finite cover of a solid torus. -/
def solid (e : Y ≃ₜ Angle × Standard.Disk) : GoodCover p :=
  (Segments.circle.prod (Segments.convex (convex_closedBall (0:ℂ) 1))).goodCover e p
    isCompact_univ.totallyBounded
    (CompactSpace.uniformContinuous_of_continuous (p.continuous.comp e.symm.continuous).fst)

/-- Product with a bounded interval, possibly open. The phase in the
second coordinate can even oscillate near an endpoint. -/
def collar {a b : ℝ} {V : Set ℝ} (hV : Convex ℝ V) (hi : V ⊆ Icc a b)
    (e : Y ≃ₜ Target × ↥V) (f : C(Target × ↥(Icc a b), Angle))
    (he : ∀ z, (p (e.symm z)).1 = f (z.1,⟨z.2.val,hi z.2.property⟩)) :
    GoodCover p := by
  let j : Target × ↥V → Target × ↥(Icc a b) := fun z => (z.1,⟨z.2.val,hi z.2.property⟩)
  have hj : Isometry j := fun _ _ => rfl
  have hb : TotallyBounded (univ : Set (Target × ↥V)) :=
    totallyBounded_preimage hj.isUniformInducing isCompact_univ.totallyBounded
  apply (Segments.torus.prod (Segments.convex hV)).goodCover e p hb
  rw [show (fun x => (p (e.symm x)).1) = f ∘ j from funext he]
  exact (CompactSpace.uniformContinuous_of_continuous f.continuous).comp hj.uniformContinuous

end GoodCover

end
end WildKnot.Energy
