import Quadrisecants.CornerPatch
import Quadrisecants.VisitsChart
import Quadrisecants.IndexSwap

/-! A crossing supplies two remote visits with a fixed radial order on
one compact set of coincidences. Both parameterizations use the same
base. Exchanging the visits multiplies the planar difference by -1. -/

namespace Quadrisecants.Face.Crossing
open Set Families EndsOfPairs Angular Family Local

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {γ : ℝ → E} {B : ℝ} (c : Crossing γ B)

include c in
theorem window_coords (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B))
    (hi : InjOn γ (Icc (-B) B)) (hm : marked (γ '' Icc (-B) B) = ∅) :
    ∃ w : Window (arc γ B), Nonempty (Coordinates w) := by
  obtain ⟨H,inv⟩ := c.chart
  obtain ⟨g,cg,hg,s,d,_,sd,_,hz,chooseR⟩ := c.focus hm
  let C : Set Base := Icc s d ×ˢ {0}
  let D := c.region g
  let p : View H (arc γ B) D := c.visit hB hc hi inv Prod.fst continuous_fst
    (fun _ e => .inl (Ioo_subset_Icc_self e.1))
  let q : View H (arc γ B) D := c.visit hB hc hi inv (fun i => g i.1 + i.2)
    ((cg.comp continuous_fst).add continuous_snd) (fun _ e => .inr (Ioo_subset_Icc_self e.2))
  let Z := zeros γ (γ 0) (Icc c.a c.b) (Icc c.u c.v)
  let f := fun i : Base => (i.1,g i.1 + i.2)
  have onC (i : Base) (e : i ∈ C) : f i ∈ Z := by
    change (i.1,g i.1 + i.2) ∈ Z
    rw [show i.2 = 0 from e.2, add_zero]
    exact hz i.1 e.1
  have sub : C ⊆ D := fun i e => c.data.inside (onC i e)
  have kC : IsCompact C := isCompact_Icc.prod isCompact_singleton
  have nC : C.Nonempty := ⟨(s,0),left_mem_Icc.mpr sd,rfl⟩
  have hloc : ∀ W, IsOpen W → C ⊆ W →
      ∃ R : Rect, C ⊆ interior R.base ∧ R.base ⊆ W ∩ D ∧ Index (diff q p) R := by
    intro W hW hCW
    let S := Shear.shear g cg
    have along (x : ℝ) (hx : x ∈ Icc s d) : (x,g x) ∈ S ⁻¹' W := by
      change (x,g x - g x) ∈ W
      rw [sub_self]
      exact hCW ⟨hx,rfl⟩
    obtain ⟨l,hl,r,hr,_,ls,dr,_,t,ht,_,box,wind,_⟩ :=
      chooseR _ (hW.preimage S.continuous) along 1 zero_lt_one
    let R : Rect := ⟨l,r,t,(ls.trans_le sd).trans dr,ht⟩
    have top : -t < (0:ℝ) := neg_lt_zero.mpr ht
    have bs : R.base ⊆ W ∩ D := by
      intro i e
      have ei : i.2 ∈ Icc (-t) t := e.2
      have h := box i.1 e.1 (g i.1 + i.2) ⟨by linarith [ei.1],by linarith [ei.2]⟩
      refine ⟨?_,h.2⟩
      have m : (i.1,g i.1 + i.2 - g i.1) ∈ W := h.1
      rwa [add_sub_cancel_left] at m
    have base : R.base ⊆ D := bs.trans inter_subset_right
    refine ⟨R,?_,bs,(p.cx.sub q.cx).mono base,?_,wind⟩
    · rw [R.interior_base]
      intro i e
      refine ⟨⟨ls.trans_le e.1.1,e.1.2.trans_lt dr⟩,?_⟩
      rw [show i.2 = 0 from e.2]
      exact ⟨top,ht⟩
    · intro i e hi0
      have hit : f i ∈ Z := by
        have he := (diff_zero q p (base e)).mp hi0
        have u := base e
        exact ⟨⟨Ioo_subset_Icc_self u.1,Ioo_subset_Icc_self u.2⟩,Eq.symm he⟩
      have eq : g i.1 = g i.1 + i.2 := hg _ hit
      have yi : i.2 = 0 := by linarith
      have xi : i.1 ∉ c.clearColumns := fun h => h ⟨f i,hit,rfl⟩
      rw [R.interior_base]
      refine ⟨⟨e.1.1.lt_of_ne (fun he => xi (he ▸ hl)),e.1.2.lt_of_ne
        (fun he => xi (he.symm ▸ hr))⟩,?_⟩
      rw [yi]
      exact ⟨top,ht⟩
  obtain ⟨l,_,r,_,_,ls,dr,_,_,_,_,_,_,ord⟩ :=
    chooseR univ isOpen_univ (fun _ _ => mem_univ _) 1 zero_lt_one
  have spanC (i : Base) (e : i ∈ C) : (f i).1 ∈ Icc l r :=
    ⟨ls.le.trans e.1.1, e.1.2.trans dr.le⟩
  let X := fun i : Base => i.1
  let Y := fun i : Base => g i.1 + i.2
  have ycont : Continuous Y := (cg.comp continuous_fst).add continuous_snd
  have pair {i j : Base} (e : X i = X j) (h : Y i = Y j) : i = j := by
    refine Prod.ext e ?_
    change g (X i) + i.2 = g (X j) + j.2 at h
    rw [e] at h
    exact add_left_cancel h
  have xmem (i : Base) (hi' : i ∈ D) : X i ∈ Icc (-B) B :=
    Ioo_subset_Icc_self (c.left (Ioo_subset_Icc_self hi'.1)).1
  have ymem (i : Base) (hi' : i ∈ D) : Y i ∈ Icc (-B) B :=
    Ioo_subset_Icc_self (c.right (Ioo_subset_Icc_self hi'.2)).1
  have first (i : Base) (a : i ∈ D) (j : Base) (b : j ∈ D) :
      p.point i = p.point j ↔ X i = X j := by
    change γ (X i) - γ 0 = γ (X j) - γ 0 ↔ _
    rw [sub_left_inj]
    exact ⟨fun e => hi (xmem i a) (xmem j b) e,congrArg γ⟩
  have second (i : Base) (a : i ∈ D) (j : Base) (b : j ∈ D) :
      q.point i = q.point j ↔ Y i = Y j := by
    change γ (Y i) - γ 0 = γ (Y j) - γ 0 ↔ _
    rw [sub_left_inj]
    exact ⟨fun e => hi (ymem i a) (ymem j b) e,congrArg γ⟩
  have apart (i : Base) (a : i ∈ D) (j : Base) (b : j ∈ D) : p.point i ≠ q.point j := by
    change γ (X i) - γ 0 ≠ γ (Y j) - γ 0
    intro e
    have lt : X i < Y j := lt_trans a.1.2 (lt_trans c.bu b.2.1)
    exact lt.ne (hi (xmem i a) (ymem j b) (sub_left_inj.mp e))
  rcases ord with left | right
  · refine ⟨⟨H,D,C,p,q,c.region_open cg,sub,kC,nC,fun i e => (onC i e).2,
      fun i e => (left _ (onC i e) (spanC i e)).2,?_⟩,
      ⟨⟨X,Y,continuous_fst,ycont,fun _ _ _ _ e => pair (Prod.mk.inj e |>.1)
        (Prod.mk.inj e |>.2),first,second,apart⟩⟩⟩
    intro W ho hs
    obtain ⟨R,ha,hb,h⟩ := hloc W ho hs
    exact ⟨R,ha,hb,h.swap⟩
  · exact ⟨⟨H,D,C,q,p,c.region_open cg,sub,kC,nC,fun i e => (onC i e).2.symm,
      fun i e => (mem_swap_orderedZeros.mp (right _ (onC i e) (spanC i e))).2,hloc⟩,
      ⟨⟨Y,X,ycont,continuous_fst,fun _ _ _ _ e => pair (Prod.mk.inj e |>.2)
        (Prod.mk.inj e |>.1),second,first,fun i a j b => (apart j b i a).symm⟩⟩⟩

include c in
theorem window (hB : 0 < B) (hc : ContinuousOn γ (Icc (-B) B))
    (hi : InjOn γ (Icc (-B) B)) (hm : marked (γ '' Icc (-B) B) = ∅) :
    Nonempty (Window (arc γ B)) := by
  obtain ⟨w,_⟩ := c.window_coords hB hc hi hm
  exact ⟨w⟩

end Quadrisecants.Face.Crossing

