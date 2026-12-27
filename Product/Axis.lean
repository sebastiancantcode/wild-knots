module

public import Product.ACover

@[expose] public section

/-! Uniform comparison under a change of angular chart. -/

namespace WildKnot.Charts
noncomputable section
open Set Topology Module Chains
open Energy (Target GoodCover PhaseChange cells part inclusionEquiv inclusionEquiv₀ excision)

variable {N E : Type} [TopologicalSpace N] [CompactSpace N]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure ExteriorCut (K : C(N,E)) (s : BallFamily E) where
  Z : Set E
  closed : IsClosed Z
  inside : range K ⊆ Z
  sub : Z ⊆ s.inner
  tiles : ConvexCover Zᶜ

namespace ExteriorCut
variable {K : C(N,E)} {s : BallFamily E} (A : ExteriorCut K s) (q : AngularAxis E)

def choose (h : range K ⊆ s.inner) : ExteriorCut K s := Classical.choice (by
  obtain ⟨Z,hZ,hk,hs,⟨T⟩⟩ := ConvexCover.closed_neighborhood s.isOpen h
  exact ⟨⟨Z,hZ,hk,hs,T⟩⟩)

omit [CompactSpace N] [FiniteDimensional ℝ E] in
theorem outerIncl : q.domain \ A.Z ⊆ domain K q :=
  fun _ h => ⟨h.1,fun hk => h.2 (A.inside hk)⟩

omit [CompactSpace N] [FiniteDimensional ℝ E] in
theorem overlapIncl (hq : s.outer ⊆ q.domain) : s.inner \ A.Z ⊆ domain K q :=
  fun _ h => A.outerIncl q ⟨hq (s.inside h.1),h.2⟩

variable (m : C(↥((range K)ᶜ),Angle))

def outerCover : GoodCover ((phases K m q).comp (ContinuousMap.inclusion (A.outerIncl q))) :=
  Classical.choice (by
    obtain ⟨T,hT⟩ := ConvexCover.axis q
    exact (hT.inter A.tiles).good _ (fun _ => rfl))

def overlapCover (hq : s.outer ⊆ q.domain) :
    GoodCover ((phases K m q).comp (ContinuousMap.inclusion (A.overlapIncl q hq))) :=
  Classical.choice (by
    obtain ⟨T,hT⟩ := ConvexCover.axis q
    exact ((hT.refine (ConvexCover.balls s) (s.inside.trans hq)).inter A.tiles).good _
      (fun _ => rfl))

end ExteriorCut

section Inner
variable (K : C(N,E)) {s : BallFamily E} {q p : AngularAxis E}

omit [CompactSpace N] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem innerIncl (hq : s.outer ⊆ q.domain) : s.inner \ range K ⊆ domain K q :=
  fun _ h => ⟨hq (s.inside h.1),h.2⟩

variable (m : C(↥((range K)ᶜ),Angle))

def innerPhase (hq : s.outer ⊆ q.domain) :=
  (phases K m q).comp (ContinuousMap.inclusion (innerIncl K hq))

def innerChange (hq : s.outer ⊆ q.domain) (hp : s.outer ⊆ p.domain)
    (g : C(s.outer,ℝ)) (B : ℝ)
    (hg : ∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) :
    PhaseChange (innerPhase K m hq) (innerPhase K m hp) where
  g := g.comp (ContinuousMap.inclusion (show s.inner \ range K ⊆ s.outer from
    fun _ h => s.inside h.1))
  B := B
  bound x := (hg ⟨x.val,s.inside x.property.1⟩).1
  congr x := (hg ⟨x.val,s.inside x.property.1⟩).2
  winding _ _ := rfl

def innerEquiv (hq : s.outer ⊆ q.domain) (hp : s.outer ⊆ p.domain)
    (g : C(s.outer,ℝ)) (B : ℝ)
    (hg : ∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) (r : ℕ) :
    (cells (innerPhase K m hq) r).all.H₁ ≃ₗ[Coeff] (cells (innerPhase K m hp) r).all.H₁ :=
  (innerChange K m hq hp g B hg).equiv r

def innerPart (q : AngularAxis E) (s : BallFamily E) (r : ℕ) :=
  part (phases K m q) r (Subtype.val ⁻¹' (s.inner \ range K))

def innerPartEquiv (hq : s.outer ⊆ q.domain) (hp : s.outer ⊆ p.domain)
    (g : C(s.outer,ℝ)) (B : ℝ)
    (hg : ∀ y : s.outer, ‖g y‖ ≤ B ∧ q.angle y = p.angle y + (g y : Angle)) (r : ℕ) :
    (innerPart K m q s r).H₁ ≃ₗ[Coeff] (innerPart K m p s r).H₁ :=
  ((inclusionEquiv r (phases K m q) (innerIncl K hq)).symm.trans
    (innerEquiv K m hq hp g B hg r)).trans (inclusionEquiv r (phases K m p) (innerIncl K hp))

end Inner

namespace ExteriorCut
variable {K : C(N,E)} {s : BallFamily E} (A : ExteriorCut K s)
  (m : C(↥((range K)ᶜ),Angle))
  (q : AngularAxis E) (hq : s.outer ⊆ q.domain) (r : ℕ)

def exterior := part (phases K m q) r (Subtype.val ⁻¹' (q.domain \ A.Z))

def overlap := part (phases K m q) r (Subtype.val ⁻¹' (s.inner \ A.Z))

omit [CompactSpace N] [FiniteDimensional ℝ E] in
theorem seam :
    (A.exterior m q r).inter (innerPart K m q s r) = A.overlap m q r := by
  unfold exterior innerPart overlap
  rw [Energy.inter]
  congr 1
  ext x
  exact ⟨fun h => ⟨h.2.1,h.1.2⟩,fun h => ⟨⟨x.property.1,h.2⟩,h.1,x.property.2⟩⟩

def wholeEquiv :
    ((A.exterior m q r).union (innerPart K m q s r)).H₁ ≃ₗ[Coeff] (system K m q r).H₁ := by
  have hu := (q.isOpen.sdiff A.closed).preimage (continuous_subtypeVal (p := (· ∈ domain K q)))
  have hv := (s.isOpen.sdiff (isCompact_range K.continuous).isClosed).preimage
    (continuous_subtypeVal (p := (· ∈ domain K q)))
  have cover : (Subtype.val ⁻¹' (q.domain \ A.Z)) ∪
      (Subtype.val ⁻¹' (s.inner \ range K)) = (univ : Set ↥(domain K q)) := by
    apply eq_univ_of_forall
    intro x
    by_cases h : x.val ∈ A.Z
    · exact Or.inr ⟨A.sub h,x.property.2⟩
    · exact Or.inl ⟨x.property.1,h⟩
  have e := excision (phases K m q) r hu hv
  rw [cover, Energy.all] at e
  exact e

def cost := max (A.outerCover q m).cost (A.overlapCover q m hq).cost

def axisPiece {n : ℕ} (hn : A.cost m q hq ≤ n) : FiniteAxisPiece (system K m q r) n := by
  obtain ⟨ho,hs⟩ := max_le_iff.mp hn
  let u := inclusionEquiv r (phases K m q) (A.outerIncl q)
  let v := inclusionEquiv r (phases K m q) (A.overlapIncl q hq)
  let w := inclusionEquiv₀ r (phases K m q) (A.overlapIncl q hq)
  obtain ⟨fu,bu⟩ := (A.outerCover q m).one_bound r
  obtain ⟨fv,bv⟩ := (A.overlapCover q m hq).one_bound r
  obtain ⟨fw,bw⟩ := (A.overlapCover q m hq).zero_bound r
  refine ⟨cells (phases K m q) r,A.exterior m q r,innerPart K m q s r,?_,?_,?_,
    Module.Finite.equiv u,?_,?_,A.wholeEquiv m q r⟩
  · rw [A.seam]
    exact Module.Finite.equiv w
  · rw [A.seam]
    exact w.finrank_eq.symm.trans_le (bw.trans hs)
  · rw [A.seam]
    exact Module.Finite.equiv v
  · rw [A.seam]
    exact v.finrank_eq.symm.trans_le (bv.trans hs)
  · exact u.finrank_eq.symm.trans_le (bu.trans ho)

end ExteriorCut

/-- Two axes on one knot have a common interior. The finite outer pieces
and finite overlap bound the change of rank uniformly in the index. -/
theorem change [T2Space N] {u : C(N,Angle)} {K : C(N,E)} (he : IsEmbedding K)
    (m : C(↥((range K)ᶜ),Angle)) {q p : AngularAxis E}
    (hq : AngularAxis.valid u K q) (hp : AngularAxis.valid u K p) :
    Close (counts K m q) (counts K m p) := by
  obtain ⟨s,g,B,hk,hd,hg⟩ := AngularAxis.common he hq hp
  let A := ExteriorCut.choose hk
  have hq' := hd.trans Set.inter_subset_left
  have hp' := hd.trans Set.inter_subset_right
  let cost := max (A.cost m q hq') (A.cost m p hp')
  refine ⟨3 * cost,fun n => ?_⟩
  let U : FiniteAxisPiece (system K m q (n+1)) cost :=
    A.axisPiece m q hq' (n+1) (le_max_left _ _)
  let V : FiniteAxisPiece (system K m p (n+1)) cost :=
    A.axisPiece m p hp' (n+1) (le_max_right _ _)
  let e : U.V.H₁ ≃ₗ[Coeff] V.V.H₁ := innerPartEquiv K m hq' hp' g B hg (n+1)
  have hf : Module.Finite Coeff (system K m q (n+1)).H₁ ↔
      Module.Finite Coeff (system K m p (n+1)).H₁ := by
    rw [Simple.finite_iff U,Simple.finite_iff V]
    exact ⟨fun _ => Module.Finite.equiv e,fun _ => Module.Finite.equiv e.symm⟩
  by_cases hu : Module.Finite Coeff (system K m q (n+1)).H₁
  · have hv := hf.mp hu
    obtain ⟨hu₁,hu₂⟩ := U.bounds hu
    obtain ⟨hv₁,hv₂⟩ := V.bounds hv
    rw [e.finrank_eq] at hu₁ hu₂
    unfold counts
    omega
  · have hv := mt hf.mpr hu
    simp [counts,finrank_of_not_finite hu,finrank_of_not_finite hv]

end
end WildKnot.Charts
