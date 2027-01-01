import Quadrisecants.Solid

/-! Both deformations on the boundary avoid the origin. -/

namespace Quadrisecants.Family.Patch

open Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K} (P : Patch w L U)

def boundary (x : frontier P.solid) : E := P.mapPoint x

def product (x : frontier P.solid) : ℂ × ℝ := (diff w.p w.q x.val.1,x.val.2)

theorem continuous_boundary : Continuous P.boundary :=
  P.cont.comp_continuous continuous_subtype_val (fun x => P.edge_mem x.property)

theorem continuous_product : Continuous P.product :=
  (P.index.cont.comp_continuous continuous_subtype_val.fst
    (fun x => (P.edge_mem x.property).1)).prodMk continuous_subtype_val.snd

theorem nonzero (x : frontier P.solid) :
    ¬ (x.val.2 = 0 ∧ diff w.p w.q x.val.1 = 0) :=
  fun e => P.edge_ne x.property ((P.zero_iff (P.edge_mem x.property)).mpr e)

theorem product_ne (x : frontier P.solid) : P.product x ≠ 0 :=
  fun e => P.nonzero x ⟨congrArg Prod.snd e,congrArg Prod.fst e⟩

theorem product_above (x : frontier P.solid) : -1 < (P.product x).2 :=
  (neg_lt_neg P.height.2).trans_le (P.edge_mem x.property).2.1

theorem deformations :
    ∃ F G : ↥(frontier P.solid) × unitInterval → E, Continuous F ∧ Continuous G ∧
      (∀ x, F (x,0) = P.boundary x) ∧ (∀ x, F (x,1) = G (x,1)) ∧
      (∀ x, G (x,0) = Secant.model w.H.ψ (P.product x)) ∧
      (∀ v, F v ≠ 0) ∧ ∀ v, G v ≠ 0 := by
  obtain ⟨F,G,cF,cG,start,join,finish,zero⟩ := column_deform w.p w.q
    (i := fun x : frontier P.solid => x.val.1) (z := fun x => x.val.2)
    continuous_subtype_val.fst continuous_subtype_val.snd
    (fun x => P.sub (P.edge_mem x.property).1)
    (fun x => (P.order _ (P.edge_mem x.property).1).2)
    (fun x => (P.edge_mem x.property).2.2.trans_lt
      (P.order _ (P.edge_mem x.property).1).1) P.product_above
  let e : ↥(frontier P.solid) × unitInterval → ↥(frontier P.solid) × ℝ :=
    fun v => (v.1,v.2)
  have ce : Continuous e := continuous_fst.prodMk continuous_snd.subtype_val
  exact ⟨F ∘ e,G ∘ e,cF.comp ce,cG.comp ce,start,join,finish,
    fun v h => P.nonzero v.1 ((zero v.1 v.2 v.2.property).1.mp h),
    fun v h => P.nonzero v.1 ((zero v.1 v.2 v.2.property).2.mp h)⟩

end
end Quadrisecants.Family.Patch

