module

public import Product.MProduct
public import Product.MStandard
public import Product.MCore
public import Product.MFusion
public import Simple.Separation

@[expose] public section

/-!
# Product knots with separated first homology

On one branch use the pullback of the knot phase, for which first
homology is unchanged by taking the product. On the other branch allow
any meridional phase. The one-sided upper estimate is uniform over these
choices, so the same binary construction separates the two branches.
-/

namespace WildKnot.Multiplicity
open Set Filter Topology Module Energy Simple TubeLift
noncomputable section

variable (F : Type) [TopologicalSpace F] [PathConnectedSpace F]

/-- No finiteness hypothesis on either homology group is required. -/
theorem equiv {X : Type} [TopologicalSpace X] (p : C(X,Target)) (r : ℕ)
    (hr : 0 < r) (hb : LoopsBound p) :
    Nonempty ((cells (base p F) r).all.H₁ ≃ₗ[Coeff] (cells p r).all.H₁) := by
  obtain ⟨c⟩ := (PathConnectedSpace.nonempty : Nonempty F)
  obtain ⟨f,hf⟩ := inj p r c
  obtain ⟨g,hg⟩ := surj (base p F) r c (fun _ _ => rfl) hr hb
  exact ⟨LinearEquiv.ofRankEq _ _
    (le_antisymm (g.rank_le_of_surjective hg) (f.rank_le_of_injective hf))⟩

theorem standard_equiv {L : Curves} (hL : IsEmbedding L) (r : ℕ) (hr : 0 < r) :
    Nonempty ((cells (base (phases L AngularAxis.standard) F) r).all.H₁ ≃ₗ[Coeff]
      (system L AngularAxis.standard r).H₁) :=
  equiv F _ r hr (standard_loops hL _ (fun _ => rfl))

theorem product_at_core (s : TubeLift.Stage) :
    ∃ N : ℕ, ∀ r : ℕ, ∃ k : ℕ, ∀ L : Curves, AngularAxis.valid s.core AngularAxis.standard →
      dist L s.core ≤ (1/2:ℝ)^k → IsEmbedding L →
      ∀ p : C(↥(domain L AngularAxis.standard) × F,Target),
        (∀ x, (p x).1 = AngularAxis.standard.angle x.1.val) →
        Module.Finite Coeff (cells p (r+1)).all.H₁ ∧
        finrank Coeff (cells p (r+1)).all.H₁ ≤ N := by
  obtain ⟨c⟩ := (PathConnectedSpace.nonempty : Nonempty F)
  obtain ⟨N,hN⟩ := at_core s
  refine ⟨N,fun r => ?_⟩
  obtain ⟨k,hk⟩ := hN r
  refine ⟨k,fun L hv hd hL p hp => ?_⟩
  have h (x) : ((p.comp (slice c)) x).1 = AngularAxis.standard.angle x.val := hp (x,c)
  obtain ⟨hf,hR⟩ := hk L hv hd hL _ h
  obtain ⟨g,hg⟩ := surj p (r+1) c (fun i j => (hp (i,j)).trans (hp (i,c)).symm)
    (Nat.succ_pos r) (standard_loops hL _ h)
  exact ⟨Module.Finite.of_surjective g hg,
    (LinearMap.finrank_le_finrank_of_surjective hg).trans hR⟩

omit [PathConnectedSpace F] in
def admissible (L : Curves) (r t : ℕ) : Prop :=
  ∃ p : C(↥(domain L AngularAxis.standard) × F,Target),
    (∀ z, (p z).1 = AngularAxis.standard.angle z.1.val) ∧
    t = finrank Coeff (cells p (r+1)).all.H₁

private theorem stage_valid (a : Branch) (n : ℕ) :
    AngularAxis.valid (a.stages n).core AngularAxis.standard := by
  have hw := core_winds (P := Clasp.tube) (θ := Clasp.Wall.framing) a.branch (Nat.zero_le n)
  rw [show a.stages 0 = start from a.branch.start] at hw
  obtain ⟨q,f,hq,hf,_⟩ := hw
  refine ⟨?_,f,?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [← hq]
    exact (AngularAxis.standard_chart _).1
  · intro x
    rw [← hq]
    exact (AngularAxis.standard_chart _).2.trans (hf x)

/-- Even allowing the second phase to vary with r, a uniform one-sided
bound can hold only for the same branch. -/
theorem separated :
    ∃ a : Words → Branch, (∀ x, finiteRanks (a x)) ∧
      ∀ x y, (∃ C : ℕ, ∀ r, ∃ t, admissible F (a y).knot r t ∧
        counts (a x).knot AngularAxis.standard r ≤ t + C) → x = y := by
  choose N k bound using product_at_core F
  obtain ⟨st,limit,same,H⟩ := controlled (Clasp.construction Clasp.Wall.framing)
    (fun n s => k s n)
  let b : Choices → Branch := fun c => ⟨st c,limit c,(H c).1,(H c).2.1⟩
  have pow {i j : ℕ} (h : i ≤ j) : (1/2:ℝ)^j ≤ (1/2:ℝ)^i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have fin (c : Choices) : finiteRanks (b c) := by
    intro n
    have hb := bound (st c n) n (limit c) (stage_valid (b c) n)
      (((H c).2.2 n).trans (pow (le_max_left _ _))) (H c).1
      (base (phases (limit c) AngularAxis.standard) F) (fun _ => rfl)
    obtain ⟨e⟩ := standard_equiv F (H c).1 (n+1) (Nat.succ_pos n)
    have := hb.1
    exact Module.Finite.equiv e
  have test : Trials (fun c => index (b c))
      (fun c => counts (limit c) AngularAxis.standard) (fun c => admissible F (limit c)) := by
    refine ⟨?_,fun c => at_block (b c) (fin c),?_⟩
    · intro c d n h
      change (st c (n+1)).degree - 1 = (st d (n+1)).degree - 1
      rw [same h]
    intro c n
    refine ⟨N (st c n),fun r => ?_⟩
    filter_upwards [eventually_ge_atTop (k (st c n) r)] with j hj d e ek t ht
    obtain ⟨p,hp,rfl⟩ := ht
    have hd := (H d).2.2 n
    rw [ek,← same e] at hd
    exact (bound (st c n) r (limit d) (stage_valid (b c) n)
      (hd.trans (pow (hj.trans (le_max_right _ _)))) (H d).1 p hp).2
  obtain ⟨f,hf⟩ := test.separate
  exact ⟨fun x => b (f x),fun x => fin (f x),hf⟩

theorem branches :
    ∃ a : Words → Branch, (∀ x, finiteRanks (a x)) ∧
      ∀ x y, (∃ p : C(↥(domain (a y).knot AngularAxis.standard) × F,Target),
        (∀ z, (p z).1 = AngularAxis.standard.angle z.1.val) ∧
        Close (counts (a x).knot AngularAxis.standard)
          (fun n => finrank Coeff (cells p (n+1)).all.H₁)) → x = y := by
  obtain ⟨a,ha,sep⟩ := separated F
  refine ⟨a,ha,?_⟩
  rintro x y ⟨p,hp,C,hC⟩
  exact sep x y ⟨C,fun r => ⟨_,⟨p,hp,rfl⟩,(hC r).1⟩⟩

end
end WildKnot.Multiplicity
