module

public import WildKnot.BoundedTorusCharts

@[expose] public section

/-!
# A finite union of small balls around a compact image

An open subset of Euclidean space can be noncompact and topologically
complicated close to its boundary. For a map from a compact space, it
suffices to work on a finite union of balls strictly inside this open
set. Choose the balls with small angular variation and with the closed
balls still inside the original domain.
-/

namespace WildKnot.Energy
open Set Metric Topology Window
noncomputable section

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] {Y : Set E}

structure Intermediate (p : C(↥Y,Target)) (f : C(X,↥Y)) where
  V : Set E
  isOpen : IsOpen V
  sub : V ⊆ Y
  compact : IsCompact (closure V)
  closure_sub : closure V ⊆ Y
  inside : ∀ x, (f x).val ∈ V
  cover : GoodCover (p.comp (ContinuousMap.inclusion sub))
  balls : ∀ i, ∃ z : X, ∃ r : ℝ, 0 < r ∧ closedBall (f z).val r ⊆ Y ∧
    ball (f z).val r ⊆ V ∧ cover.U i = Subtype.val ⁻¹' ball (f z).val r

namespace Intermediate
variable {p : C(↥Y,Target)} {f : C(X,↥Y)} (A : Intermediate p f)

def through : C(X,↥A.V) :=
  ⟨fun x => ⟨(f x).val,A.inside x⟩,(f.continuous.subtypeVal).subtype_mk _⟩

omit [NormedSpace ℝ E] in
theorem factors : (ContinuousMap.inclusion A.sub).comp A.through = f := rfl

omit [NormedSpace ℝ E] in
theorem pullsBack : (p.comp (ContinuousMap.inclusion A.sub)).comp A.through = p.comp f := rfl

private def nested {V B : Set E} (h : B ⊆ V) :
    ↥((Subtype.val : ↥V → E) ⁻¹' B) ≃ₜ ↥B where
  toFun x := ⟨x.val.val,x.property⟩
  invFun y := ⟨⟨y.val,h y.property⟩,y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtypeVal.subtypeVal.subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

private theorem simple {V B : Set E} (h : B ⊆ V) (hc : Convex ℝ B) (hn : B.Nonempty) :
    SimplyConnectedSpace ((Subtype.val : ↥V → E) ⁻¹' B) := by
  have : ContractibleSpace ↥B := hc.contractibleSpace hn
  have : ContractibleSpace ↥((Subtype.val : ↥V → E) ⁻¹' B) := (nested h).contractibleSpace
  infer_instance

private theorem overlap {V B : Set E} (h : B ⊆ V) (hc : Convex ℝ B) :
    (Subtype.val : ↥V → E) ⁻¹' B = ∅ ∨ IsPathConnected ((Subtype.val : ↥V → E) ⁻¹' B) := by
  rcases eq_empty_or_nonempty B with a | a
  · exact Or.inl (by rw [a,preimage_empty])
  · have := simple h hc a
    exact Or.inr (isPathConnected_iff_pathConnectedSpace.mpr inferInstance)

variable (p f)

omit [NormedSpace ℝ E] in
private theorem radius (hY : IsOpen Y) (x : X) :
    ∃ r : ℝ, 0 < r ∧ closedBall (f x).val r ⊆ Y ∧
      ∀ y : Y, y.val ∈ ball (f x).val r → ‖(p y).1 - (p (f x)).1‖ < 1/2 := by
  let S := (fun y => (p y).1) ⁻¹' ball (p (f x)).1 (1/2)
  have ho : IsOpen (Subtype.val '' S) :=
    hY.isOpenMap_subtypeVal S (isOpen_ball.preimage p.continuous.fst)
  have hm : (f x).val ∈ Subtype.val '' S := ⟨f x,mem_ball_self (by norm_num),rfl⟩
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hm)
  refine ⟨r,hr,fun y hy => ?_,fun y hy => ?_⟩
  · obtain ⟨u,_,rfl⟩ := hs hy
    exact u.property
  · obtain ⟨u,hu,he⟩ := hs (ball_subset_closedBall hy)
    rw [← dist_eq_norm,← Subtype.ext he]
    exact hu

theorem exists_of_compact [ProperSpace E] [CompactSpace X] (hY : IsOpen Y) :
    Nonempty (Intermediate p f) := by
  classical
  choose r hr hclosed hsmall using radius p f hY
  let B (x : X) := ball (f x).val (r x)
  let D (x : X) := closedBall (f x).val (r x)
  obtain ⟨F,hF⟩ := (isCompact_range f.continuous.subtypeVal).elim_finite_subcover B
    (fun _ => isOpen_ball) (by
      rintro _ ⟨x,rfl⟩
      exact mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  let V := ⋃ i : F, B i.val
  let W := ⋃ i : F, D i.val
  have ini (i : F) : B i.val ⊆ V := subset_iUnion (fun j : F => B j.val) i
  have hW : IsCompact W := isCompact_iUnion fun _ => isCompact_closedBall _ _
  have hw : V ⊆ W := iUnion_mono fun _ => ball_subset_closedBall
  have hY' : W ⊆ Y := iUnion_subset fun i => hclosed i.val
  have sub := hw.trans hY'
  have hV (x) : (f x).val ∈ V := by
    obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hF (mem_range_self x))
    exact ini ⟨i,hi⟩ he
  let q := p.comp (ContinuousMap.inclusion sub)
  let U (i : F) := (Subtype.val : ↥V → E) ⁻¹' B i.val
  let a (i : F) := (p (f i.val)).1
  have short (i : F) (y : U i) : ‖(q y.val).1 - a i‖ < 1/2 :=
    hsmall i.val (ContinuousMap.inclusion sub y.val) y.property
  let g (i : F) : C(↥(U i),ℝ) := ⟨fun y => diff ((q y.val).1 - a i) + diff (a i),
    continuous_iff_continuousAt.mpr fun y =>
      ((diff_cont (short i y)).comp_of_eq
        ((q.continuous.comp continuous_subtypeVal).fst.sub continuous_const).continuousAt
        rfl).add continuousAt_const⟩
  refine ⟨{
    V := V
    isOpen := isOpen_iUnion fun _ => isOpen_ball
    sub := sub
    compact := hW.closure_of_subset hw
    closure_sub := (closure_minimal hw hW.isClosed).trans hY'
    inside := hV
    cover := {
      J := F
      U := U
      isOpen := fun _ => isOpen_ball.preimage continuous_subtypeVal
      cover := fun y => (mem_iUnion (x := y.val) (s := fun i : F => B i.val)).mp y.property
      simple := fun i => simple (ini i) (convex_ball _ _) ⟨_,mem_ball_self (hr i.val)⟩
      overlap := fun i j =>
        overlap (B := B i.val ∩ B j.val) (inter_subset_left.trans (ini i))
          ((convex_ball _ _).inter (convex_ball _ _))
      g := g
      lifts := ?_
      bound := ?_ }
    balls := fun i => ⟨i.val,r i.val,hr i.val,hclosed i.val,ini i,rfl⟩ }⟩
  · intro i y
    change ((diff ((q y.val).1 - a i) + diff (a i) : ℝ) : Angle) = (q y.val).1
    rw [AddCircle.coe_add,diff_coe,diff_coe,sub_add_cancel]
  · refine ⟨1,zero_le_one,fun i x y => ?_⟩
    have h₁ := short i x
    have h₂ := short i y
    rw [← diff_norm] at h₁ h₂
    change diff ((q x.val).1 - a i) + diff (a i) -
      (diff ((q y.val).1 - a i) + diff (a i)) ≤ 1
    linarith [abs_lt.mp h₁,abs_lt.mp h₂]

def ofCompact [ProperSpace E] [CompactSpace X] (hY : IsOpen Y) :
    Intermediate p f := Classical.choice (exists_of_compact p f hY)

end Intermediate
end
end WildKnot.Energy
