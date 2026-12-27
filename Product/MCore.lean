module

public import Simple.OuterBound
public import Simple.WholeTube
public import Simple.Vanishing

@[expose] public section

/-!
# The upper bound is independent of the meridional phase

For a whole tube, the local vanishing theorem only fixes the angular
phase. Keep the second phase untouched in the bounded gauge change.
The compact exterior estimate is then uniform in that phase as well.
-/

namespace WildKnot.Multiplicity
open Set Filter Topology Module Energy Simple
noncomputable section

theorem near_core (s : TubeLift.Stage) (hv : AngularAxis.valid s.core AngularAxis.standard) :
    ∃ N : ℕ, ∀ r : ℕ, 0 < r → ∀ᶠ L : Curves in 𝓝 s.core, IsEmbedding L →
      ∀ p : C(↥(domain L AngularAxis.standard),Target),
        (∀ x, (p x).1 = AngularAxis.standard.angle x.val) →
        Module.Finite Coeff (cells p r).all.H₁ ∧ finrank Coeff (cells p r).all.H₁ ≤ N := by
  obtain ⟨W,H,g,B,fit,hi,hq,hb,ha,rooms,hc,hp,hj,hu⟩ :=
    wholeTube s (K := s.core) (fun _ => rfl) hv
  obtain ⟨A⟩ := exists_exterior_data hi hq g hb rooms
  have hin : ∀ᶠ L : Curves in 𝓝 s.core, ∀ x ∈ (univ : Set Circle), L x ∈ interior A.Z := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    exact continuous_eval.continuousAt (x := (s.core,x)) |>.tendsto.eventually
      (isOpen_interior.eventually_mem (A.around (mem_range_self x)))
  refine ⟨A.E + A.S,fun r hr => ?_⟩
  let η : ℝ := 1 / (32 * (r : ℝ))
  have hη : 0 < η := by unfold η; positivity
  have cost : (r:ℝ) * η ≤ 1/32 := by
    unfold η
    field_simp
    exact le_rfl
  filter_upwards [hin,W.stable (fit η hη)] with L hL fl el p hfirst
  have hZ : range L ⊆ A.Z :=
    range_subset_iff.mpr (fun x => interior_subset (hL x (mem_univ _)))
  have hI : H \ range L ⊆ domain L AngularAxis.standard := fun _ h => ⟨hq h.1,h.2⟩
  let g' : C(↥(domain L AngularAxis.standard),ℝ) :=
    g.comp ⟨Subtype.val,continuous_subtypeVal⟩
  let θ : C(↥(domain L AngularAxis.standard),Angle) :=
    ⟨fun x => (p x).1 + (g' x : Angle),
      p.continuous.fst.add ((AddCircle.continuous_mk' _).comp g'.continuous)⟩
  let q := θ.prodMk (ContinuousMap.snd.comp p)
  have hq' (x) : (q x).1 = AngularAxis.standard.angle x.val + (g x.val : Angle) :=
    congrArg (· + (g x.val : Angle)) (hfirst x)
  have he (x : ↥(H \ range L)) :
      ((q.comp (.inclusion hI)) x).1 = (W.place x.val).1 :=
    (hq' _).trans (ha _ x.property.1).symm
  have hs := tube_vanish hc hp hj hu (hZ.trans A.sub) fl el hr cost _ he
  obtain ⟨hf,hR⟩ := A.rank_bound hZ hI q hq' r hs
  let P : PhaseChange q p := ⟨g',B,fun x => hb x.val,fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨Module.Finite.equiv (P.equiv r),(P.equiv r).finrank_eq ▸ hR⟩

theorem at_core (s : TubeLift.Stage) :
    ∃ N : ℕ, ∀ r : ℕ, ∃ k : ℕ, ∀ L : Curves, AngularAxis.valid s.core AngularAxis.standard →
      dist L s.core ≤ (1/2:ℝ)^k → IsEmbedding L →
      ∀ p : C(↥(domain L AngularAxis.standard),Target),
        (∀ x, (p x).1 = AngularAxis.standard.angle x.val) →
        Module.Finite Coeff (cells p (r+1)).all.H₁ ∧
        finrank Coeff (cells p (r+1)).all.H₁ ≤ N := by
  by_cases hv : AngularAxis.valid s.core AngularAxis.standard
  · obtain ⟨N,hN⟩ := near_core s hv
    refine ⟨N,fun r => ?_⟩
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp (hN (r+1) (Nat.succ_pos r))
    obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hε (show (1/2:ℝ) < 1 by norm_num)
    exact ⟨k,fun _ _ hd => he (Metric.mem_ball.mpr (hd.trans_lt hk))⟩
  · exact ⟨0,fun _ => ⟨0,fun _ h => (hv h).elim⟩⟩

end
end WildKnot.Multiplicity
