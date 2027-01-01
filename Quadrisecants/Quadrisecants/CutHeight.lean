import Quadrisecants.CutHeightPair
import Quadrisecants.EndCollarDense
import Quadrisecants.CenteredArc

/-!
# A small height cut from dense flatness

Pick a short parameter window around the marked point. Reverse the
chart at either end as needed so that its positive heights point into
the window. The ambient extension agrees with each coordinate on a
closed chart ball and has no other zeros on the arc.
-/

namespace Quadrisecants
open Set Metric
noncomputable section

namespace EndCollar
variable {Y : Type*} [MetricSpace Y] {f : ℝ → Y} {a b p : ℝ} {U : Set Y}

theorem DenseCharts.cutHeight (dense : DenseCharts f a b) (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) (hp : p ∈ Ioo a b) (ou : IsOpen U) (mem : f p ∈ U) :
    ∃ P : CutHeight (f '' Icc a b) (f p) U, ∃ c d : ℝ,
      a < c ∧ c < p ∧ p < d ∧ d < b ∧ P.left.center = f c ∧ P.right.center = f d := by
  have hp' := Ioo_subset_Icc_self hp
  obtain ⟨W,sub,charts⟩ := window_of_dense dense hf hp' (ou.mem_nhds mem)
  obtain ⟨Z,center,small,apart⟩ := W.select hi hp' ou sub charts
  have ac := W.start.resolve_left (fun h => hp.1.ne' h.1)
  have db := W.stop.resolve_left (fun h => hp.2.ne h.1)
  let l : W.sites := ⟨W.c,Or.inl rfl,ac.le,W.left.le.trans hp.2.le⟩
  let r : W.sites := ⟨W.d,Or.inr rfl,hp.1.le.trans W.right.le,db.le⟩
  have neither (i : W.sites) : f p ∉ (Z i).solid :=
    fun h => (small i h).2 (Or.inr (Or.inl rfl))
  have missA (i : W.sites) : f a ∉ (Z i).solid := fun h => (small i h).2 (Or.inl rfl)
  have missB (i : W.sites) : f b ∉ (Z i).solid :=
    fun h => (small i h).2 (Or.inr (Or.inr rfl))
  obtain ⟨B,bc,bs,bu⟩ := (Z l).directed hf hi (W.interior_sites l) (center l)
    (missA l) (missB l) (neither l)
  obtain ⟨C,cd,cs,cu⟩ := (Z r).directed hf hi (W.interior_sites r) (center r)
    (missA r) (missB r) (neither r)
  have sep : Disjoint B.solid C.solid := by
    rw [bs,cs]
    exact apart (show l ≠ r from fun e => (W.left.trans W.right).ne (congrArg Subtype.val e))
  have left (t) (ht : t ∈ Icc a b) (hit : f t ∈ B.solid) :
      0 < B.height (f t) ↔ t ∈ Ioo W.c W.d := by
    obtain ⟨tp,h⟩ := (bu t ht hit).1 W.left
    exact h.trans (and_iff_left (tp.trans W.right)).symm
  have right (t) (ht : t ∈ Icc a b) (hit : f t ∈ C.solid) :
      0 < C.height (f t) ↔ t ∈ Ioo W.c W.d := by
    obtain ⟨pt,h⟩ := (cu t ht hit).2 W.right
    exact h.trans (and_iff_right (W.left.trans pt)).symm
  have win : f '' Icc W.c W.d ⊆ U :=
    (image_mono (subset_inter (Icc_subset_Icc ac.le db.le) Subset.rfl)).trans sub
  obtain ⟨P,hb,hc⟩ := CutHeight.pair hf hi ac W.left W.right db ou win B C bc cd
    (bs.subset.trans ((small l).trans sdiff_subset))
    (cs.subset.trans ((small r).trans sdiff_subset)) sep
    (fun h => neither l (bs.subset h)) (fun h => neither r (cs.subset h)) left right
  exact ⟨P,W.c,W.d,ac,W.left,W.right,db,(congrArg CutBall.center hb).trans bc,
    (congrArg CutBall.center hc).trans cd⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem DenseFlat.cutHeight {g : ℝ → E} {V : Set E} (dense : DenseFlat g a b)
    (hd : Module.finrank ℝ E = 3) (hf : ContinuousOn g (Icc a b)) (hi : InjOn g (Icc a b))
    (hp : p ∈ Ioo a b) (ou : IsOpen V) (mem : g p ∈ V) :
    Nonempty (CutHeight (g '' Icc a b) (g p) V) := by
  have charts : DenseCharts g a b := dense.charts hd (Topology.IsOpenEmbedding.id)
  obtain ⟨P,_⟩ := charts.cutHeight hf hi hp ou mem
  exact ⟨P⟩

end EndCollar

open EndCollar Wild

theorem Family.ParamArc.cutHeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K U : Set E} (A : Family.ParamArc K) (hd : Module.finrank ℝ E = 3)
    (hp : A.p ∈ Ioo A.a A.b)
    (dense : ∀ c d, A.a ≤ c → d ≤ A.b → c < d → ∃ t ∈ Ioo c d, FlatAt K (A.k t))
    (ou : IsOpen U) (mem : (0 : E) ∈ U) : Nonempty (CutHeight K (0 : E) U) := by
  have flat : DenseFlat A.k A.a A.b := by
    unfold DenseFlat
    rwa [A.image]
  have h := flat.cutHeight hd A.cont A.inj hp ou (A.center.symm ▸ mem)
  rwa [A.image,A.center] at h

end
end Quadrisecants
