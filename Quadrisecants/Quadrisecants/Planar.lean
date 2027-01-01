import Quadrisecants.Tip
import Quadrisecants.Approach
import Quadrisecants.FoldState
import Quadrisecants.TailMoves

/-!
# The residual fold phase as one planar separation question

After compact components have been cleared, only one chart-existence
statement remains. It concerns an arc of the unit sphere and two incoming
paths. It does not mention radii, ambient motions, or infinite sequences.
This file does not assume that an arbitrary angular projection is tame.
-/

noncomputable section
namespace Quadrisecants.Planar

open Set Angular Obstruction Families Matching FoldTails Pipeline Stages

/-- Explicit geometric input. In the application the unit sphere is
two-dimensional. The two incoming paths need not be simple. -/
def Separates (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ (h : ℝ → E) (α l u r β : ℝ), Approach.Incoming h α l u r β →
    Nonempty (Tip.Horizontal h l u r)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {γ η ξ : ℝ → E} {a b c B : ℝ} {V : Set (ℝ × ℝ)}

theorem delete_whole (hs : Separates E) (htwo : TwoVisits γ B)
    (ha : a ≤ c) (hb : b ≤ c) (hc : 0 < c)
    (hcont : ContinuousOn ξ (Icc (-c) c)) (hi : InjOn ξ (Icc (-c) c))
    (h0 : ξ 0 = 0) (ht : Windows.AtMostTwo ξ c)
    (he : pairs (look ξ) (tails a b) ⊆ ⋃₀ whole γ B a b)
    (hw : V ∈ whole γ B a b) (keep : V ⊆ pairs (look ξ) (tails a b)) :
    Windows.Delete ξ c V := by
  obtain ⟨l,u,r,hf,_⟩ := hw.2
  have sub := (tails_subset ha hb).trans dom_subset
  have z : (0 : ℝ) ∈ Icc (-c) c := ⟨neg_nonpos.mpr hc.le,hc.le⟩
  obtain ⟨α,β,hinc⟩ := Approach.incoming htwo he hw hf keep
    ((continuousOn_angular hcont hi z).mono sub) (fun t h => norm_angular hi z (sub h))
  obtain ⟨D⟩ := hs _ _ _ _ _ _ hinc
  obtain ⟨W⟩ := D.window hf hinc.simple hinc.image
  apply W.delete h0 hcont hi ht
  intro q hq
  have h := keep hq
  exact ⟨⟨sub h.1.1,sub h.1.2⟩,h.2⟩

theorem fold_move (hs : Separates E) (hc : c ∈ Ioo 0 B) (htwo : TwoVisits γ B)
    (h0 : η 0 = 0) (hcont : ContinuousOn η (Icc (-c) c)) (hi : InjOn η (Icc (-c) c))
    (hr : rayPairs η c = rayPairs γ c \ ⋃₀ compacts γ B)
    (ha : a ≤ c) (hb : b ≤ c)
    (hh : pairs (look η) (tails a b) = ⋃₀ whole γ B a b)
    (hV : V ∈ FoldState.patches γ B a b) :
    Peel.Moves η c (FoldState.patches γ B a b) V := by
  intro e he
  change Windows.Delete (e ∘ η) c V
  by_cases hd : Disjoint (rayPairs (e ∘ η) c) V
  · exact Windows.delete_empty hd
  obtain ⟨p,hp,hv⟩ := not_disjoint_iff.mp hd
  obtain ⟨A,hA,_,hξ⟩ := he.remaining
  obtain ⟨hw,keep⟩ := FoldState.live ha hb hh hξ hA hV (p := p) ⟨hv,hp⟩
  exact delete_whole hs htwo ha hb hc.1 (e.continuous.comp_continuousOn hcont)
    (e.injective.comp_injOn hi) ((congrArg e h0).trans he.zero)
    (FoldState.two_visits hc.2 htwo hr hξ)
    (FoldState.current_subset ha hb hh hξ) hw keep

theorem inner_interval (ha : a ∈ Ioo 0 c) (hb : b ∈ Ioo 0 c) :
    ∃ d ∈ Ioc 0 c, punctured (-d) d 0 ⊆ tails a b := by
  have h := lt_min ha.1 hb.1
  have hd := half_lt_self h
  have h₁ := hd.trans_le (min_le_left _ _)
  have h₂ := hd.trans_le (min_le_right _ _)
  refine ⟨min a b / 2,⟨half_pos h,(h₁.trans ha.2).le⟩,?_⟩
  intro t ht
  have hn : t ≠ 0 := ht.2
  rcases hn.lt_or_gt with hn|hn
  · exact .inl ⟨(neg_lt_neg h₁).trans_le ht.1.1,hn⟩
  · exact .inr ⟨hn,ht.1.2.trans_lt h₂⟩

variable [FiniteDimensional ℝ E] [Nontrivial E]

omit [Nontrivial E] in
theorem fold_phase (hs : Separates E) (hc : c ∈ Ioo 0 B) (htwo : TwoVisits γ B)
    (h0 : η 0 = 0) (hcont : ContinuousOn η (Icc (-c) c)) (hi : InjOn η (Icc (-c) c))
    (hr : rayPairs η c = rayPairs γ c \ ⋃₀ compacts γ B)
    (ha : a ∈ Ioo 0 c) (hb : b ∈ Ioo 0 c)
    (hh : pairs (look η) (tails a b) = ⋃₀ whole γ B a b) :
    ∃ d ∈ Ioc 0 c, ∃ f, Clears η d (reversedFolds γ B) f := by
  obtain ⟨d,hd,hin⟩ := inner_interval ha hb
  let M := Peel.system h0 c (FoldState.patches γ B a b)
  let N := TailMoves.innerSystem M hd.2
  have hout := (tails_subset ha.2.le hb.2.le).trans dom_subset
  obtain ⟨V,hV⟩ := FoldCover.reversedFolds_schedule htwo
  have cover (C) (hC : C ∈ reversedFolds γ B) (p) (hp : p ∈ C)
      (_ : p ∈ rayPairs η d) : ∃ n, p ∈ V n := by
    obtain ⟨n,hn,_⟩ := hV.once C hC
    exact ⟨n,hn.symm ▸ hp⟩
  have steps (n : ℕ) : CanOpen η d N.H N.good (V n) := by
    rcases hV.stage n with hem | h
    · rw [hem]
      exact canOpen_empty _ _ _ _
    have hm : V n ∩ (tails a b ×ˢ tails a b) ∈ FoldState.patches γ B a b :=
      ⟨V n,h,rfl⟩
    exact TailMoves.canOpen_inner M hd.2 hin hout (Peel.canOpen h0 hm
      (fold_move hs hc htwo h0 hcont hi hr ha.2.le hb.2.le hh hm))
  have sub : Icc (-d) d ⊆ Icc (-c) c := Icc_subset_Icc (neg_le_neg hd.2) hd.2
  obtain ⟨f,hf,_⟩ := realize_steps _ hd.1 (hcont.mono sub) (hi.mono sub)
    N.H N.good N.init N.start N.id N.uc N.radius V cover steps
  exact ⟨d,hd,f,hf⟩

/-- The input homeomorphism is allowed to move the center. Translation
back to the origin leaves all angular comparisons unchanged. -/
theorem after_compacts (hs : Separates E) (hc : c ∈ Ioo 0 B)
    (hcont : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (htwo : TwoVisits γ B) (e : E ≃ₜ E) (he : Clears γ c (compacts γ B) e)
    (hr : Residual γ B c e) : Wild.FlatAt (γ '' Icc (-B) B) (γ 0) := by
  by_contra hw
  have hB := hc.1.trans hc.2
  let k := e.trans (Homeomorph.subRight (e (γ 0)))
  have hk : (k ∘ γ) 0 = 0 := sub_self _
  have hl : look (k ∘ γ) = look (e ∘ γ) := by
    funext t
    change Columns.direction (e (γ t) - e (γ 0) - (e (γ 0) - e (γ 0))) =
      Columns.direction (e (γ t) - e (γ 0))
    rw [sub_self,sub_zero]
  have hp : rayPairs (k ∘ γ) c = rayPairs (e ∘ γ) c :=
    congrArg (fun f => pairs f (punctured (-c) c 0)) hl
  have hclear : Clears γ c (compacts γ B) k := by
    refine ⟨?_,hp.subset.trans he.subset,fun C hC => (he.avoids C hC).mono_left hp.subset⟩
    intro t ht
    change ‖e (γ t) - e (γ 0) - (e (γ 0) - e (γ 0))‖ = _
    rw [sub_self,sub_zero,he.radius t ht]
  obtain ⟨a,ha,b,hb,hh,_⟩ :=
    shorten_current hB hcont hi hw htwo hc.1 (hp.trans hr)
  have sub : Icc (-c) c ⊆ Icc (-B) B := Icc_subset_Icc (neg_le_neg hc.2.le) hc.2.le
  obtain ⟨d,hd,f,hf⟩ := fold_phase hs hc htwo hk
    (k.continuous.comp_continuousOn (hcont.mono sub)) (k.injective.comp_injOn (hi.mono sub))
    (hp.trans hr) ha hb hh
  exact hw (flat_of_opens hB hcont hi htwo (combine hc.2.le hd hclear hf))

/-- Conditional strengthening of the recurrence theorem. Under planar
separation, compact components alone must recur at the center, even
after discarding any prescribed finite list. -/
theorem compact_recurs (hs : Separates E) (hB : 0 < B)
    (hcont : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬Wild.FlatAt (γ '' Icc (-B) B) (γ 0)) (htwo : TwoVisits γ B)
    {F : Set (Set (ℝ × ℝ))} (hf : F.Finite) {b : ℝ} (hb : 0 < b) :
    ∃ C ∈ compacts γ B, C ∉ F ∧ ∃ p ∈ C, p ∈ rayPairs γ b := by
  obtain ⟨a,ha,hd⟩ := avoid_finite hB hcont hi hw htwo
    (hf.inter_of_left (compacts γ B)) (fun _ h => h.2.1)
  let c := min a b
  have hc : c ∈ Ioo 0 B := ⟨lt_min ha.1 hb, (min_le_left _ _).trans_lt ha.2⟩
  by_contra hn
  have dis (C) (hC : C ∈ compacts γ B) : Disjoint (rayPairs γ c) C := by
    by_cases h : C ∈ F
    · exact (hd C ⟨h,hC⟩).mono_left (monotone_pairs (min_le_left _ _))
    exact disjoint_left.mpr fun p hp hm =>
      hn ⟨C,hC,h,p,hm,monotone_pairs (min_le_right _ _) hp⟩
  have he : Clears γ c (compacts γ B) (Homeomorph.refl E) :=
    ⟨fun _ _ => rfl,Subset.rfl,dis⟩
  apply hw
  apply after_compacts hs hc hcont hi htwo _ he
  refine Subset.antisymm (fun p hp => ⟨hp,?_⟩) sdiff_subset
  rintro ⟨C,hC,hm⟩
  exact disjoint_left.mp (dis C hC) hp hm

theorem infinite_compacts (hs : Separates E) (hB : 0 < B)
    (hcont : ContinuousOn γ (Icc (-B) B)) (hi : InjOn γ (Icc (-B) B))
    (hw : ¬Wild.FlatAt (γ '' Icc (-B) B) (γ 0)) (htwo : TwoVisits γ B) :
    (compacts γ B).Infinite := by
  intro hf
  obtain ⟨C,hC,hn,_⟩ := compact_recurs hs hB hcont hi hw htwo hf hB
  exact hn hC

end Quadrisecants.Planar
