module

public import Product.Charts

@[expose] public section

/-! Finite convex covers on the exterior and the Mayer–Vietoris overlap.
A linear coordinate system on the ambient space gives closed boxes
whose complements are finite unions of open half spaces. -/

namespace WildKnot.Charts
noncomputable section
open Set Metric Filter Topology
open Energy (Target GoodCover)

variable {N E : Type} [TopologicalSpace N] [CompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ConvexCover (V : Set E) where
  J : Type
  [finite : Fintype J]
  U : J → Set E
  isOpen : ∀ i, IsOpen (U i)
  convex : ∀ i, Convex ℝ (U i)
  sub : ∀ i, U i ⊆ V
  cover : ∀ x ∈ V, ∃ i, x ∈ U i

attribute [instance] ConvexCover.finite

namespace ConvexCover

variable {V W : Set E} (T : ConvexCover V) (S : ConvexCover W)

def balls (s : BallFamily E) : ConvexCover s.inner where
  J := s.balls
  U i := ball i.val.1 i.val.2
  isOpen _ := isOpen_ball
  convex _ := convex_ball _ _
  sub i _ h := mem_iUnion₂.mpr ⟨i.val,i.property,h⟩
  cover x h := by
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp h
    exact ⟨⟨i,hi⟩,he⟩

def inter : ConvexCover (V ∩ W) where
  J := T.J × S.J
  U i := T.U i.1 ∩ S.U i.2
  isOpen i := (T.isOpen _).inter (S.isOpen _)
  convex i := (T.convex _).inter (S.convex _)
  sub i := inter_subset_inter (T.sub _) (S.sub _)
  cover x h := by
    obtain ⟨i,hi⟩ := T.cover x h.1
    obtain ⟨j,hj⟩ := S.cover x h.2
    exact ⟨(i,j),hi,hj⟩

def refine (h : W ⊆ V) : ConvexCover W where
  J := T.J × S.J
  U i := T.U i.1 ∩ S.U i.2
  isOpen i := (T.isOpen _).inter (S.isOpen _)
  convex i := (T.convex _).inter (S.convex _)
  sub i := inter_subset_right.trans (S.sub _)
  cover x hx := by
    obtain ⟨i,hi⟩ := T.cover x (h hx)
    obtain ⟨j,hj⟩ := S.cover x hx
    exact ⟨(i,j),hi,hj⟩

def iInter {I : Type} [Fintype I] (A : I → Set E) (H : ∀ i, ConvexCover (A i)) :
    ConvexCover (⋂ i, A i) := by
  classical
  exact {
    J := ∀ i, (H i).J
    U := fun j => ⋂ i, (H i).U (j i)
    isOpen := fun _ => isOpen_iInter_of_finite fun i => (H i).isOpen _
    convex := fun _ => convex_iInter fun i => (H i).convex _
    sub := fun _ => iInter_mono fun i => (H i).sub _
    cover := fun x hx => by
      choose j hj using fun i => (H i).cover x (mem_iInter.mp hx i)
      exact ⟨j,mem_iInter.mpr hj⟩ }

def Short (q : AngularAxis E) : Prop := ∀ i, ∃ a : Angle, ∀ y ∈ T.U i, q.angle y ≠ a

variable {T} {q : AngularAxis E}

theorem Short.inter (h : T.Short q) : (T.inter S).Short q := by
  intro i
  obtain ⟨a,ha⟩ := h i.1
  exact ⟨a,fun y hy => ha y hy.1⟩

theorem Short.refine (h : T.Short q) (sub : W ⊆ V) : (T.refine S sub).Short q := by
  intro i
  obtain ⟨a,ha⟩ := h i.1
  exact ⟨a,fun y hy => ha y hy.1⟩

theorem simple (h : W ⊆ V) (hc : Convex ℝ W) (hn : W.Nonempty) :
    SimplyConnectedSpace ((Subtype.val : ↥V → E) ⁻¹' W) := by
  let e : ↥((Subtype.val : ↥V → E) ⁻¹' W) ≃ₜ ↥W := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun y => ⟨⟨y.val,h y.property⟩,y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtypeVal.subtypeVal.subtype_mk _
    continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have : ContractibleSpace ↥W := hc.contractibleSpace hn
  have : ContractibleSpace ↥((Subtype.val : ↥V → E) ⁻¹' W) := e.contractibleSpace
  infer_instance

theorem overlap (h : W ⊆ V) (hc : Convex ℝ W) :
    (Subtype.val : ↥V → E) ⁻¹' W = ∅ ∨
      IsPathConnected ((Subtype.val : ↥V → E) ⁻¹' W) := by
  rcases eq_empty_or_nonempty W with hW | hW
  · exact .inl (by rw [hW,preimage_empty])
  · have := simple h hc hW
    exact .inr (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)

theorem Short.good (h : T.Short q) (p : C(↥V,Target))
    (hp : ∀ x : V, (p x).1 = q.angle x.val) : Nonempty (GoodCover p) := by
  classical
  choose a ha using h
  let J := {i : T.J // (T.U i).Nonempty}
  let U (i : J) := (Subtype.val : ↥V → E) ⁻¹' T.U i.val
  let b (i : J) := WildKnot.AngularAxis.representative (a i.val)
  have avoid (i : J) (x : U i) : (p x.val).1 ≠ (b i : Angle) := by
    rw [hp,show (b i : Angle) = a i.val from WildKnot.AngularAxis.representative_coe _]
    exact ha _ x.val.val x.property
  let g (i : J) : C(↥(U i),ℝ) :=
    ⟨fun x => (AddCircle.equivIco (1:ℝ) (b i) (p x.val).1).val,
      continuous_iff_continuousAt.mpr fun x => continuousAt_subtypeVal.comp
        ((AddCircle.continuousAt_equivIco _ _ (avoid i x)).comp_of_eq
          (p.continuous.comp continuous_subtypeVal).fst.continuousAt rfl)⟩
  exact ⟨{
    J := J
    U := U
    isOpen := fun i => (T.isOpen _).preimage continuous_subtypeVal
    cover := fun y => by
      obtain ⟨i,hi⟩ := T.cover _ y.property
      exact ⟨⟨i,y.val,hi⟩,hi⟩
    simple := fun i => simple (T.sub _) (T.convex _) i.property
    overlap := fun i j => overlap (W := T.U i.val ∩ T.U j.val)
      (inter_subset_left.trans (T.sub _)) ((T.convex _).inter (T.convex _))
    g := g
    lifts := fun _ _ => AddCircle.coe_equivIco
    bound := by
      refine ⟨1,zero_le_one,fun i x y => ?_⟩
      have hx : g i x < b i + 1 :=
        (AddCircle.equivIco (1:ℝ) (b i) (p x.val).1).property.2
      have hy : b i ≤ g i y :=
        (AddCircle.equivIco (1:ℝ) (b i) (p y.val).1).property.1
      linarith }⟩

variable [FiniteDimensional ℝ E]

def coords : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

def coord (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp coords.toContinuousLinearMap

def box (x : E) (d : ℝ) : Set E :=
  {y | ∀ i, |coord i y - coord i x| ≤ d}

theorem box_inside (x : E) {V : Set E} (hv : IsOpen V) (hx : x ∈ V) :
    ∃ d > 0, box x d ⊆ V := by
  let e := (coords (E := E))
  have h : e x ∈ e.symm ⁻¹' V := by simpa using hx
  obtain ⟨d,hd,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hv.preimage e.symm.continuous).mem_nhds h)
  refine ⟨d,hd,fun y hy => ?_⟩
  have h' : e y ∈ closedBall (e x) d := by
    rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hd.le]
    intro i
    rw [Real.norm_eq_abs]
    exact hy i
  simpa using hs h'

theorem center (x : E) {d : ℝ} (hd : 0 < d) : x ∈ interior (box x d) := by
  apply mem_interior_iff_mem_nhds.mpr
  have ho : IsOpen (⋂ i, {y | |coord i y - coord i x| < d}) :=
    isOpen_iInter_of_finite fun i =>
      isOpen_lt (((coord i).continuous.sub continuous_const).abs) continuous_const
  refine mem_of_superset (ho.mem_nhds (mem_iInter.mpr fun i => ?_)) ?_
  · simp [hd]
  · exact fun y hy i => le_of_lt (mem_iInter.mp hy i)

theorem closed_box (x : E) (d : ℝ) : IsClosed (box x d) := by
  rw [show box x d = ⋂ i, {y | |coord i y - coord i x| ≤ d} by ext; simp [box]]
  exact isClosed_iInter fun i =>
    isClosed_le (((coord i).continuous.sub continuous_const).abs) continuous_const

def outside (x : E) (d : ℝ) : ConvexCover (box x d)ᶜ where
  J := Fin (Module.finrank ℝ E) × Bool
  U i := if i.2 then {y | coord i.1 x + d < coord i.1 y}
    else {y | coord i.1 y < coord i.1 x - d}
  isOpen i := by
    split
    · exact isOpen_lt continuous_const (coord _).continuous
    · exact isOpen_lt (coord _).continuous continuous_const
  convex i := by
    split
    · exact convex_halfSpace_gt (coord _).isLinear _
    · exact convex_halfSpace_lt (coord _).isLinear _
  sub i := by
    intro y hy h
    have hh := abs_le.mp (h i.1)
    split at hy
    · change coord i.1 x + d < coord i.1 y at hy
      linarith
    · change coord i.1 y < coord i.1 x - d at hy
      linarith
  cover y h := by
    change ¬ ∀ i, |coord i y - coord i x| ≤ d at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    rcases lt_abs.mp hi with lt|gt
    · refine ⟨(i,true),?_⟩
      change coord i x + d < coord i y
      linarith
    · refine ⟨(i,false),?_⟩
      change coord i y < coord i x - d
      linarith

theorem thick_neighborhood {K : C(N,E)} {V : Set E} (ho : IsOpen V) (h : range K ⊆ V) :
    ∃ Z : Set E, IsClosed Z ∧ range K ⊆ interior Z ∧ Z ⊆ V ∧ Nonempty (ConvexCover Zᶜ) := by
  classical
  choose d hd hs using fun x : N =>
    box_inside (K x) ho (h (mem_range_self x))
  let B (x : N) := box (K x) (d x)
  have hc : range K ⊆ ⋃ i, interior (B i) := by
    rintro _ ⟨x,rfl⟩
    exact mem_iUnion.mpr ⟨x,center _ (hd x)⟩
  obtain ⟨s,hcov⟩ := (isCompact_range K.continuous).elim_finite_subcover _
    (fun _ => isOpen_interior) hc
  refine ⟨⋃ i : s, B i.val,isClosed_iUnion_of_finite (fun _ => closed_box _ _),?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hcov hx)
    exact interior_mono (subset_iUnion (fun i : s => B i.val) ⟨i,hi⟩) hx
  · exact iUnion_subset fun i => hs i.val
  · rw [compl_iUnion]
    exact ⟨iInter _ fun _ => outside _ _⟩

theorem closed_neighborhood {K : C(N,E)} {V : Set E} (ho : IsOpen V) (h : range K ⊆ V) :
    ∃ Z : Set E, IsClosed Z ∧ range K ⊆ Z ∧ Z ⊆ V ∧ Nonempty (ConvexCover Zᶜ) := by
  obtain ⟨Z,hz,hk,hs,ht⟩ := thick_neighborhood ho h
  exact ⟨Z,hz,hk.trans interior_subset,hs,ht⟩

open WildKnot.AngularAxis (halfTurn zero_ne_half)

theorem axis (q : AngularAxis E) : ∃ T : ConvexCover q.domain, T.Short q := by
  classical
  let s := q.s
  have small (x : s.outer) : ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ ball x.val d, q.angle y ≠ q.angle x.val + halfTurn := by
    have hc : ContinuousAt q.angle x.val := q.continuous _ x.property
    have hn : q.angle x.val ≠ q.angle x.val + halfTurn := by
      intro he
      exact zero_ne_half (add_left_cancel ((add_zero _).trans he))
    obtain ⟨d,hd,hsub⟩ := Metric.mem_nhds_iff.mp (hc.eventually_ne hn)
    exact ⟨d,hd,fun _ h => hsub h⟩
  choose d hd hsmall using small
  have hc : s.outer ⊆ ⋃ x : s.outer, ball x.val (d x) :=
    fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball_self (hd _)⟩
  obtain ⟨b,hb⟩ := s.compact.elim_finite_subcover _ (fun _ => isOpen_ball) hc
  let B := balls s
  let T : ConvexCover s.inner := {
    J := B.J × ↥b
    U := fun i => B.U i.1 ∩ ball i.2.val.val (d i.2.val)
    isOpen := fun i => (B.isOpen _).inter isOpen_ball
    convex := fun i => (B.convex _).inter (convex_ball _ _)
    sub := fun i => inter_subset_left.trans (B.sub _)
    cover := fun y hy => by
      obtain ⟨i,hi⟩ := B.cover y hy
      obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp (hb (s.inside hy))
      exact ⟨(i,⟨j,hj⟩),hi,he⟩ }
  exact ⟨T,fun i => ⟨q.angle i.2.val.val + halfTurn,fun _ hy => hsmall _ _ hy.2⟩⟩

end ConvexCover
end
end WildKnot.Charts
