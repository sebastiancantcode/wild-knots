module

public import WildKnot.AngularAxis
public import WildKnot.Cut

@[expose] public section

/-!
# Uniform control of nearby embeddings in a fixed solid torus

We start with an embedding of an open neighborhood into the interior of
the product torus. A strict angular error at one parametrization suffices
to produce a controlled periodic lift for all nearby embeddings, even
when none of them are locally flat.
-/

open Topology Set Filter
namespace WildKnot
open Standard TubeLift
noncomputable section

/-- An embedding on an open neighborhood, written as a function whose
values outside the open set play no role. -/
structure Window where
  U : Set (ℂ × ℝ)
  isOpen : IsOpen U
  place : ℂ × ℝ → Solid
  continuous : ∀ x ∈ U, ContinuousAt place x
  injective : InjOn place U
  inside : ∀ x ∈ U, ‖(place x).2.val‖ < 1

namespace Window
variable (W : Window) {K : Curves} {η : ℝ}

def Fits (K : Curves) (η : ℝ) : Prop :=
  ∀ x, K x ∈ W.U ∧ dist (W.place (K x)).1 (Placement.param x) < η

theorem stable (h : W.Fits K η) : ∀ᶠ L in 𝓝 K, W.Fits L η := by
  have ht : ∀ᶠ L in 𝓝 K, ∀ x ∈ (univ : Set Circle),
      L x ∈ W.U ∧ dist (W.place (L x)).1 (Placement.param x) < η := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have he : ContinuousAt (fun p : Curves × Circle => p.1 p.2) (K,x) :=
      continuous_eval.continuousAt
    have hd : ContinuousAt (fun p : Curves × Circle =>
        dist (W.place (p.1 p.2)).1 (Placement.param p.2)) (K,x) :=
      ((W.continuous _ (h x).1).comp_of_eq he rfl).fst.dist
        (Placement.param.continuous.comp continuous_snd).continuousAt
    exact (he.tendsto.eventually (W.isOpen.eventually_mem (h x).1)).and
      (hd.tendsto.eventually (gt_mem_nhds (h x).2))
  exact ht.mono fun _ hl x => hl x (mem_univ x)

/-- Real branch of the angle centered at the origin. -/
def diff (x : Angle) : ℝ := AngularAxis.representative x - 1

theorem diff_coe (x : Angle) : (diff x : Angle) = x := by
  simp [diff]

theorem diff_norm (x : Angle) : |diff x| = ‖x‖ := by
  have h : AngularAxis.representative x ∈ Ico (1/2 : ℝ) (1/2 + 1) :=
    (AddCircle.equivIco (1:ℝ) (1/2) x).property
  have e : |diff x| ≤ |(1:ℝ)|/2 := by
    rw [abs_one, abs_le]
    unfold diff
    constructor <;> linarith [h.1,h.2]
  exact ((AddCircle.norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).mpr e).symm.trans
    (congrArg Norm.norm (diff_coe x))

theorem diff_cont {x : Angle} (h : ‖x‖ < 1/2) : ContinuousAt diff x := by
  have ne : x ≠ AngularAxis.halfTurn := by
    intro he
    have n : ‖AngularAxis.halfTurn‖ = |(1/2 : ℝ)| :=
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by norm_num)
    rw [he,n] at h
    norm_num at h
  exact (AngularAxis.representative_cont ne).sub continuousAt_const

structure Coordinates (W : Window) (K : Curves) (η : ℝ) where
  f : C(Angle, ℝ)
  z : C(Angle, Disk)
  small : ∀ x, |f x| < η
  image : ∀ x, Lift.base f z x = W.place (K (Placement.param.symm x))
  emb : IsEmbedding (Lift.base f z)
  inside : ∀ x, ‖(z x).val‖ < 1

def coordinates (h : W.Fits K η) (hη : η ≤ 1/2) (he : IsEmbedding K) :
    W.Coordinates K η := by
  let a := Placement.param.symm
  let p (x : Angle) := W.place (K (a x))
  have hc : Continuous p := by
    refine continuous_iff_continuousAt.mpr (fun x => ?_)
    exact (W.continuous _ (h (a x)).1).comp_of_eq (K.continuous.comp a.continuous).continuousAt rfl
  have small (x : Angle) : ‖(p x).1 - x‖ < η := by
    have hx := (h (a x)).2
    rw [Placement.param.apply_symm_apply,dist_eq_norm] at hx
    exact hx
  let f : C(Angle,ℝ) := ⟨fun x => diff ((p x).1-x),
    continuous_iff_continuousAt.mpr fun x =>
      (diff_cont ((small x).trans_le hη)).comp_of_eq (hc.fst.sub continuous_id).continuousAt rfl⟩
  let z : C(Angle,Disk) := ⟨fun x => (p x).2,hc.snd⟩
  have eq (x : Angle) : Lift.base f z x = p x := by
    refine Prod.ext ?_ rfl
    change x + (diff ((p x).1 - x) : Angle) = (p x).1
    rw [diff_coe,add_sub_cancel]
  refine ⟨f,z,fun x => (diff_norm _).trans_lt (small x),eq,?_,fun x =>
    W.inside _ (h (a x)).1⟩
  rw [show Lift.base f z = p from funext eq]
  apply (hc.isClosedEmbedding _).isEmbedding
  exact fun x y e => a.injective (he.injective
    (W.injective (h (a x)).1 (h (a y)).1 e))

variable {W} (C : W.Coordinates K η)

def Coordinates.line : Cut.Line Disk η := Cut.Line.ofCircle C.f C.z C.emb C.small

theorem Coordinates.radius : ∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ u, ‖(C.line.curve u).2.val‖ ≤ d := by
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_subtypeVal.comp C.z.continuous).norm.continuousOn
  exact ⟨_,norm_nonneg _,C.inside x,fun u => hx (mem_univ (u : Angle))⟩

theorem Coordinates.full : range C.line.curve = Cut.down ⁻¹' (W.place '' range K) := by
  change range (Cut.up C.f C.z) = _
  rw [Cut.full]
  congr 1
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,mem_range_self _,(C.image x).symm⟩
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨Placement.param x,by rw [C.image,Homeomorph.symm_apply_apply]⟩

end Window
end
end WildKnot
