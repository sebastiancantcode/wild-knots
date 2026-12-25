module

public import WildKnot.GraphEnergyIncl
public import WildKnot.Window

@[expose] public section

/-!
# Finiteness from a compact graph and a bounded change of angle

A surjection induced by an interior compact subset factors through a finite
family of open balls. These balls can be chosen small enough for the angle
to have a bounded real lift on each. On an exterior, use a finite convex
cover for the original angle, then add the bounded correction to each lift.
-/

namespace WildKnot.Energy
open Set Topology Metric Chains
noncomputable section

theorem GoodCover.adjusted {X : Type} [TopologicalSpace X] {p : C(X,Target)}
    (A : GoodCover p) (g : C(X,ℝ)) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    (p' : C(X,Target)) (hp : ∀ x, (p' x).1 = (p x).1 + (g x : Angle)) :
    Nonempty (GoodCover p') := by
  obtain ⟨M,hM,hA⟩ := A.bound
  refine ⟨{
    J := A.J
    U := A.U
    isOpen := A.isOpen
    cover := A.cover
    simple := A.simple
    overlap := A.overlap
    g := fun i => ⟨fun x => A.g i x + g x.val,
      (A.g i).continuous.add (g.continuous.comp continuous_subtypeVal)⟩
    lifts := ?_
    bound := ?_ }⟩
  · intro i x
    change ((A.g i x + g x.val : ℝ) : Angle) = _
    rw [AddCircle.coe_add,A.lifts,hp]
  · refine ⟨M + 2*|B|, by positivity, fun i x y => ?_⟩
    have hg (u) : |g u| ≤ |B| := (hb u).trans (le_abs_self B)
    change A.g i x + g x.val - (A.g i y + g y.val) ≤ _
    linarith [hA i x y, (abs_le.mp (hg x.val)).2, (abs_le.mp (hg y.val)).1]

theorem ConvexCover.Short.adjusted {V : Set Ambient} {T : ConvexCover V} {q : AngularAxis}
    (h : T.Short q) (g : C(Ambient,ℝ)) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    (p : C(↥V,Target)) (hp : ∀ x, (p x).1 = q.angle x.val + (g x.val : Angle)) :
    Nonempty (GoodCover p) := by
  let f : C(↥V,ℝ) := ⟨fun x => g x.val, g.continuous.comp continuous_subtypeVal⟩
  let p₀ : C(↥V,Target) := ⟨fun x => ((p x).1 - (f x : Angle),(p x).2),
    (p.continuous.fst.sub ((AddCircle.continuous_mk' _).comp f.continuous)).prodMk
      p.continuous.snd⟩
  obtain ⟨A⟩ := h.good p₀ (by
    intro x
    change (p x).1 - (g x.val : Angle) = _
    rw [hp,add_sub_cancel_right])
  exact A.adjusted f (fun x => hb x.val) p (fun x => (sub_add_cancel _ _).symm)

theorem exterior_finite {q : AngularAxis} {Z : Set Ambient}
    (cover : ConvexCover Zᶜ) (g : C(Ambient,ℝ)) {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B)
    (p : C(↥(q.domain \ Z),Target)) (hp : ∀ x, (p x).1 = q.angle x.val + (g x.val : Angle))
    (r : ℕ) :
    Module.Finite Coeff (cells p r).all.H₁ ∧ Module.Finite Coeff (cells p r).all.complex.H₀ := by
  obtain ⟨T,hT⟩ := ConvexCover.axis q
  obtain ⟨A⟩ := (hT.inter cover).adjusted g hb p hp
  exact ⟨(A.one_bound r).1,(A.zero_bound r).1⟩

theorem ConvexCover.good_of_small {V : Set Ambient} (T : ConvexCover V)
    (p : C(↥V,Target)) (hn : ∀ i, (T.U i).Nonempty)
    (h : ∀ i, ∃ a : Angle, ∀ x : ↥V, x.val ∈ T.U i → dist (p x).1 a < 1/2) :
    Nonempty (GoodCover p) := by
  choose a ha using h
  let U (i : T.J) := (Subtype.val : ↥V → Ambient) ⁻¹' T.U i
  let d (i : T.J) (x : U i) := (p x.val).1 - a i
  have hd (i : T.J) (x : U i) : ‖d i x‖ < 1/2 := by
    unfold d
    rw [← dist_eq_norm]
    exact ha _ _ x.property
  have hc (i : T.J) : Continuous (d i) :=
    (p.continuous.comp continuous_subtypeVal).fst.sub continuous_const
  let g (i : T.J) : C(↥(U i),ℝ) :=
    ⟨fun x => AngularAxis.representative (a i) + Window.diff (d i x),
      continuous_iff_continuousAt.mpr fun x => continuousAt_const.add
        ((Window.diff_cont (hd i x)).comp_of_eq (hc i).continuousAt rfl)⟩
  refine ⟨{
    J := T.J
    U := U
    isOpen := fun i => (T.isOpen _).preimage continuous_subtypeVal
    cover := fun x => T.cover x.val x.property
    simple := fun i => simple (T.sub i) (T.convex i) (hn i)
    overlap := fun i j => overlap (W := T.U i ∩ T.U j) (inter_subset_left.trans (T.sub i))
      ((T.convex i).inter (T.convex j))
    g := g
    lifts := ?_
    bound := ?_ }⟩
  · intro i x
    change ((AngularAxis.representative (a i) + Window.diff (d i x) : ℝ) : Angle) = _
    rw [AddCircle.coe_add,AngularAxis.representative_coe,Window.diff_coe]
    exact add_sub_cancel _ _
  · refine ⟨1,zero_le_one,fun i x y => ?_⟩
    have h' (z) := abs_lt.mp ((Window.diff_norm (d i z)).trans_lt (hd i z))
    change AngularAxis.representative (a i) + Window.diff (d i x) -
      (AngularAxis.representative (a i) + Window.diff (d i y)) ≤ 1
    linarith [(h' x).2,(h' y).1]

/-- A finite good neighborhood of any compact subset of the interior. -/
theorem good_neighborhood {X G : Set Ambient} (p : C(↥X,Target))
    (hg : IsCompact G) (hi : G ⊆ interior X) :
    ∃ V : Set Ambient, G ⊆ V ∧ ∃ h : V ⊆ X, Nonempty (GoodCover (p.comp (.inclusion h))) := by
  let c (x : G) : X := ⟨x.val,interior_subset (hi x.property)⟩
  have small (x : G) : ∃ d > 0, ball x.val d ⊆ X ∧
      ∀ y : X, y.val ∈ ball x.val d → dist (p y).1 (p (c x)).1 < 1/2 := by
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (hi x.property))
    obtain ⟨s,hs',ha⟩ := Metric.continuousAt_iff.mp (p.continuous.fst.continuousAt (x := c x))
      (1/2) (by norm_num)
    exact ⟨min r s,lt_min hr hs',(ball_subset_ball (min_le_left r s)).trans hs,
      fun y hy => ha ((mem_ball.mp hy).trans_le (min_le_right r s))⟩
  choose d hd hsub ha using small
  have hc : G ⊆ ⋃ x : G, ball x.val (d x) :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hd _)⟩
  obtain ⟨s,hs⟩ := hg.elim_finite_subcover _ (fun _ => isOpen_ball) hc
  let V := ⋃ x : s, ball x.val.val (d x.val)
  have h : V ⊆ X := iUnion_subset fun i => hsub i.val
  let T : ConvexCover V := {
    J := ↥s
    U := fun i => ball i.val.val (d i.val)
    isOpen := fun _ => isOpen_ball
    convex := fun _ => convex_ball _ _
    sub := fun i => subset_iUnion (fun x : s => ball x.val.val (d x.val)) i
    cover := fun _ hx => mem_iUnion.mp hx }
  refine ⟨V,?_,h,T.good_of_small _ (fun i => ⟨i.val.val,mem_ball_self (hd _)⟩)
    (fun i => ⟨(p (c i.val)).1,fun x => ha i.val (ContinuousMap.inclusion h x)⟩)⟩
  intro x hx
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion.mpr ⟨⟨i,hi⟩,he⟩

/-- Factor the map on homology through the finite neighborhood. -/
theorem finite_of_compact_inclusion {X G : Set Ambient} (p : C(↥X,Target)) (r : ℕ)
    (hGX : G ⊆ X) (hg : IsCompact G) (hi : G ⊆ interior X)
    (hb : Function.Bijective (incl p r hGX)) :
    Module.Finite Coeff (cells p r).all.H₁ ∧
      Module.Finite Coeff (cells (p.comp (.inclusion hGX)) r).all.H₁ := by
  obtain ⟨V,hGV,hVX,⟨A⟩⟩ := good_neighborhood p hg hi
  have hA := (A.one_bound r).1
  have hs : Function.Surjective (incl p r hVX) := by
    intro x
    obtain ⟨z,rfl⟩ := hb.2 x
    exact ⟨_,incl_comp p r hVX hGV z⟩
  have hf := Module.Finite.of_surjective (incl p r hVX) hs
  exact ⟨hf,Module.Finite.equiv (LinearEquiv.ofBijective (incl p r hGX) hb).symm⟩

end
end WildKnot.Energy
