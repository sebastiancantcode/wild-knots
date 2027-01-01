import Quadrisecants.MovingPatch
import Quadrisecants.GridDiagram
import Quadrisecants.IndexSwap

/-! On any subset of the ball of moving viewpoints, projection to the
base identifies the physical fibers with the planar zero sets. -/

namespace Quadrisecants.Family

open Set Metric

theorem Index.congr {R : Rect} {d e : Base → ℂ} (h : Index d R) (he : EqOn e d R.base) :
    Index e R := by
  obtain ⟨n, hn, hw⟩ := h.wind
  refine ⟨h.cont.congr he, fun i hi hz => h.inside i hi ((he hi).symm.trans hz), n, hn, ?_⟩
  obtain ⟨hb, ht, hl, hr⟩ := h.edges
  have eq : ∀ x ∈ Icc R.l R.r, ∀ y ∈ Icc (-R.t) R.t, phaseOf d x y = phaseOf e x y :=
    fun _ hx _ hy => congrArg NormedSpace.normalize (he (show (_,_) ∈ R.base from ⟨hx,hy⟩)).symm
  exact (Face.turn_congr R.lr.le (neg_le_self R.ht.le) hb ht hl hr eq).symm.trans hw

namespace Patch.Moving

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K L U : Set E} {w : Window K} {P : Patch w L U} {ε : ℝ}

theorem index (h : P.Moving ε) : Family.Index (P.d 0) P.R :=
  P.index.congr h.initial

variable {O : Set E}

theorem source_sub (h : P.Moving ε) (s : O ⊆ ball (0 : E) ε) :
    P.solid ∩ P.mapPoint ⁻¹' O ⊆ interior P.solid := by
  rintro ⟨i,z⟩ ⟨⟨hi,hz⟩,hy⟩
  have hm := s hy
  obtain ⟨hd,he⟩ := (h.hit _ hm i hi z hz).mp rfl
  rw [P.interior_solid]
  exact ⟨h.inside _ hm i hi hd, show z ∈ Ioo (-P.η) P.η from
    he.symm ▸ abs_lt.mp (h.bound _ hm i hi)⟩

theorem avoids (h : P.Moving ε) (s : O ⊆ ball (0 : E) ε) :
    ∀ x ∈ frontier P.solid, P.mapPoint x ∉ O :=
  fun _ hx hy => hx.2 (h.source_sub s ⟨P.edge_mem hx,hy⟩)

theorem open_source (h : P.Moving ε) (s : O ⊆ ball (0 : E) ε) (ho : IsOpen O) :
    IsOpen (P.solid ∩ P.mapPoint ⁻¹' O) :=
  isOpen_on_preimage P.cont ho (h.avoids s)

theorem restricted_hit (h : P.Moving ε) (s : O ⊆ ball (0 : E) ε) {y : O}
    {x : ↥(P.solid ∩ P.mapPoint ⁻¹' O)} (he : restricted P.mapPoint P.solid O x = y) :
    P.d y.val x.val.1 = 0 ∧ x.val.2 = P.level y.val x.val.1 :=
  (h.hit _ (s y.property) _ x.property.1.1 _ x.property.1.2).mp (congrArg Subtype.val he)

noncomputable def diagram (h : P.Moving ε) {O : Set E} (s : O ⊆ ball (0 : E) ε) :
    Grid.Diagram (restricted P.mapPoint P.solid O) where
  R := P.R
  p x := x.val.1
  d y := P.d y.val
  proper := proper_on_preimage P.compact P.cont
  proj := continuous_subtype_val.fst
  inj := by
    intro y x hx x' hx' he
    have eq : x.val.1 = x'.val.1 := he
    exact Subtype.ext (Prod.ext eq (((h.restricted_hit s (y := y) (x := x) hx).2.trans
      (congrArg (P.level y.val) eq)).trans (h.restricted_hit s (y := y) (x := x') hx').2.symm))
  cont := by
    have cc : Continuous (fun z : ↥O × Base => (z.1.val, z.2)) :=
      continuous_fst.subtype_val.prodMk continuous_snd
    have sub : MapsTo (fun z : ↥O × Base => (z.1.val, z.2))
        (univ ×ˢ P.R.base) (ball 0 ε ×ˢ P.R.base) :=
      fun z hz => ⟨s z.1.property,hz.2⟩
    change ContinuousOn (fun z : ↥O × Base => P.d z.1.val z.2) (univ ×ˢ P.R.base)
    simpa only [Function.comp_def, Function.uncurry] using h.cont_d.comp cc.continuousOn sub
  inside := fun y => h.inside _ (s y.property)
  hit := by
    intro y i hi hd
    have hy := s y.property
    have hz : P.level y.val i ∈ Icc (-P.η) P.η := abs_le.mp (h.bound _ hy i hi).le
    have he := (h.hit _ hy i hi _ hz).mpr ⟨hd,rfl⟩
    have hm : P.mapPoint (i, P.level y.val i) ∈ O := he.symm ▸ y.property
    exact ⟨⟨(i, P.level y.val i), ⟨hi,hz⟩, hm⟩, Subtype.ext he, rfl⟩

end Patch.Moving
end Quadrisecants.Family
