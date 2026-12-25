module

public import WildKnot.ComplementSystem
public import WildKnot.BoundedTorusCover

@[expose] public section

/-!
# Finite convex covers for exteriors

An open set may be covered by finitely many convex open subsets of ambient
space. If the angular coordinate misses a point on each, this constructs
a good cover with angular oscillation at most one. Intersections preserve
this property and allow cutting away a common closed neighborhood.
-/

namespace WildKnot.Energy
noncomputable section
open Set Topology Metric

abbrev Ambient := ℂ × ℝ

structure ConvexCover (V : Set Ambient) where
  J : Type
  [finite : Fintype J]
  U : J → Set Ambient
  isOpen : ∀ i, IsOpen (U i)
  convex : ∀ i, Convex ℝ (U i)
  sub : ∀ i, U i ⊆ V
  cover : ∀ x ∈ V, ∃ i, x ∈ U i

attribute [instance] ConvexCover.finite

namespace ConvexCover

variable {V W : Set Ambient} (T : ConvexCover V) (S : ConvexCover W)

def balls (s : BallFamily) : ConvexCover s.inner where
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

def iInter {I : Type} [Fintype I] (A : I → Set Ambient) (H : ∀ i, ConvexCover (A i)) :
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

def Short (q : AngularAxis) : Prop := ∀ i, ∃ a : Angle, ∀ y ∈ T.U i, q.angle y ≠ a

variable {T} {q : AngularAxis}

theorem Short.inter (h : T.Short q) : (T.inter S).Short q := by
  intro i
  obtain ⟨a,ha⟩ := h i.1
  exact ⟨a,fun y hy => ha y hy.1⟩

theorem Short.refine (h : T.Short q) (sub : W ⊆ V) : (T.refine S sub).Short q := by
  intro i
  obtain ⟨a,ha⟩ := h i.1
  exact ⟨a,fun y hy => ha y hy.1⟩

theorem simple (h : W ⊆ V) (hc : Convex ℝ W) (hn : W.Nonempty) :
    SimplyConnectedSpace ((Subtype.val : ↥V → Ambient) ⁻¹' W) := by
  let e : ↥((Subtype.val : ↥V → Ambient) ⁻¹' W) ≃ₜ ↥W := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun y => ⟨⟨y.val,h y.property⟩,y.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := continuous_subtypeVal.subtypeVal.subtype_mk _
    continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _ }
  have : ContractibleSpace ↥W := hc.contractibleSpace hn
  have : ContractibleSpace ↥((Subtype.val : ↥V → Ambient) ⁻¹' W) := e.contractibleSpace
  infer_instance

theorem overlap (h : W ⊆ V) (hc : Convex ℝ W) :
    (Subtype.val : ↥V → Ambient) ⁻¹' W = ∅ ∨
      IsPathConnected ((Subtype.val : ↥V → Ambient) ⁻¹' W) := by
  rcases eq_empty_or_nonempty W with hW | hW
  · exact .inl (by rw [hW,preimage_empty])
  · have := simple h hc hW
    exact .inr (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)

theorem Short.good (h : T.Short q) (p : C(↥V,Target))
    (hp : ∀ x : V, (p x).1 = q.angle x.val) : Nonempty (GoodCover p) := by
  classical
  choose a ha using h
  let J := {i : T.J // (T.U i).Nonempty}
  let U (i : J) := (Subtype.val : ↥V → Ambient) ⁻¹' T.U i.val
  let b (i : J) := AngularAxis.representative (a i.val)
  have avoid (i : J) (x : U i) : (p x.val).1 ≠ (b i : Angle) := by
    rw [hp,show (b i : Angle) = a i.val from AngularAxis.representative_coe _]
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

end ConvexCover
end
end WildKnot.Energy
