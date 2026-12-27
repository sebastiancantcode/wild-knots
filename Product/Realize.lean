module

public import Product.Primitive
public import Product.Integral.Winding

@[expose] public section
namespace WildKnot.Integral
noncomputable section
open Topology Set Filter unitInterval AngularAxis
open Singular (Simplex)
open Singular.PathModel (interval)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} (c : Chain E 2 →ₗ[ℤ] ℤ)
    (hc : ∀ a ∈ onSet 3 U, c (boundary 2 a) = 0)
    (m : C(↥V,Angle))
    (he : ∀ (ξ : Simplex E 2) (hs : ξ.Within V) (L : C(I,ℝ)),
      (∀ t, (L t : Angle) = m ⟨ξ.val (interval t).val,hs _ (interval t).property⟩) →
      (c (gen ξ) : ℝ) =
        (L 1 - baseLift (L 1 : Angle)) - (L 0 - baseLift (L 0 : Angle)))

include he in
theorem local_discrepancy (hv : IsOpen V) (x : ↥V) :
    ContinuousAt (fun y : ↥V => (c (gen (lineEdge x.val y.val)) : ℝ) + baseLift (m y)) x := by
  let a : C(↥V,Angle) := ⟨fun y => m y - m x,m.continuous.sub continuous_const⟩
  let W := {z | a z ≠ halfTurn}
  have hw : IsOpen W := isOpen_ne_fun a.continuous continuous_const
  have hx : x ∈ W := by change m x - m x ≠ halfTurn; rw [sub_self]; exact zero_ne_half
  have hh : IsOpen ((Subtype.val : ↥V → E) '' W) := hv.isOpenEmbedding_subtypeVal.isOpenMap W hw
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hh _ ⟨x,hx,rfl⟩
  have sub : Metric.ball x.val r ⊆ V := hs.trans (Subtype.coe_image_subset _ _)
  have good (z : ↥V) (hz : z.val ∈ Metric.ball x.val r) : a z ≠ halfTurn := by
    obtain ⟨w,hw,h⟩ := hs hz
    exact (Subtype.ext h : w = z) ▸ hw
  let F (z : ↥V) := representative (a z) + baseLift (m x)
  have lift (z : ↥V) : (F z : Angle) = m z := by
    unfold F
    rw [AddCircle.coe_add,representative_coe,baseLift_coe]
    exact sub_add_cancel _ _
  have cf (z : ↥V) (hz : z.val ∈ Metric.ball x.val r) : ContinuousAt F z :=
    ((representative_cont (good z hz)).comp a.continuous.continuousAt).add continuousAt_const
  apply ((cf x (Metric.mem_ball_self hr)).sub
    (continuousAt_const (y := F x - baseLift (m x)))).congr_of_eventuallyEq
  filter_upwards [continuous_subtypeVal.continuousAt (Metric.ball_mem_nhds x.val hr)] with y hy
  let ξ := lineEdge x.val y.val
  have hξ : ξ.Within (Metric.ball x.val r) :=
    line_within (convex_ball _ _) (Metric.mem_ball_self hr) hy
  have hV : ξ.Within V := fun u hu => sub (hξ u hu)
  let p : C(I,↥V) := ⟨fun t => ⟨ξ.val (interval t).val,hV _ (interval t).property⟩,
    (ξ.cont.comp (continuous_subtypeVal.comp interval.continuous)).subtype_mk _⟩
  have p0 : p 0 = x := Subtype.ext (by change (lineEdge x.val y.val).val (interval 0).val = _; simp [line_val])
  have p1 : p 1 = y := Subtype.ext (by change (lineEdge x.val y.val).val (interval 1).val = _; simp [line_val])
  let L : C(I,ℝ) := ⟨F ∘ p,continuous_iff_continuousAt.mpr fun t =>
    (cf (p t) (hξ _ (interval t).property)).comp p.continuous.continuousAt⟩
  have h := he ξ hV L (fun t => lift (p t))
  rw [show L 1 = F y from congrArg F p1,show L 0 = F x from congrArg F p0,lift,lift] at h
  change (c (gen ξ) : ℝ) + baseLift (m y) = F y - (F x - baseLift (m x))
  rw [h]
  ring

include hc he in
theorem realize_relative (ho : IsOpen U) (hv : IsOpen V) (hs : V ⊆ U)
    (A : Set E) (hA : IsClosed A) (ha : U ∩ A ⊆ V) :
    ∃ g : C(↥U,Angle), ∀ x : ↥U, ∀ h : x.val ∈ A, g x = m ⟨x.val,ha ⟨x.property,h⟩⟩ := by
  obtain ⟨P,hP⟩ := average c hc ho
  have hp : Continuous (fun y : ↥U => (P y : Angle)) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply ((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp (hP x)).congr_of_eventuallyEq
    filter_upwards with y
    change (P y : Angle) = ((P y - (c (gen (lineEdge x.val y.val)) : ℝ) : ℝ) : Angle)
    rw [AddCircle.coe_sub]
    have zero (n : ℤ) : ((n : ℝ) : Angle) = 0 :=
      (AddCircle.coe_eq_zero_iff _).mpr ⟨n,by simp⟩
    rw [zero,sub_zero]
  let j : C(↥V,↥U) := ⟨Set.inclusion hs,continuous_inclusion hs⟩
  have ht : Continuous (fun y : ↥V => P (j y) + baseLift (m y)) := by
    rw [continuous_iff_continuousAt]
    intro x
    apply (((hP (j x)).comp j.continuous.continuousAt).add
      (local_discrepancy c m he hv x)).congr_of_eventuallyEq
    filter_upwards with y
    change P (j y) + baseLift (m y) = P (j y) - (c (gen (lineEdge x.val y.val)) : ℝ) +
      ((c (gen (lineEdge x.val y.val)) : ℝ) + baseLift (m y))
    abel
  let D : Set ↥U := Subtype.val ⁻¹' A
  let k : C(↥D,↥V) := ⟨fun z => ⟨z.val.val,ha ⟨z.val.property,z.property⟩⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩
  let w : C(↥D,ℝ) := ⟨_,ht.comp k.continuous⟩
  obtain ⟨G,hG⟩ := w.exists_restrict_eq (hA.preimage continuous_subtypeVal)
  refine ⟨⟨fun y => ((G y : ℝ) : Angle) - (P y : Angle),
    ((AddCircle.continuous_mk' _).comp G.continuous).sub hp⟩,fun x h => ?_⟩
  have eq : G x = P x + baseLift (m ⟨x.val,ha ⟨x.property,h⟩⟩) := DFunLike.congr_fun hG ⟨x,h⟩
  change (G x : Angle) - (P x : Angle) = _
  rw [eq,AddCircle.coe_add,baseLift_coe,add_sub_cancel_left]

end
end WildKnot.Integral
