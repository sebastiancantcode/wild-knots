module

public import Product.Compare
public import Product.Realize

@[expose] public section

/-! Continuation of an arbitrary integral character along an isotopy. -/
namespace WildKnot.ProductTrack
noncomputable section
open Set Topology unitInterval

variable {N Z : Type} [TopologicalSpace N] [CompactSpace N] [T2Space N]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

def clock : C(I,ℝ) := ⟨fun t => 2*t.val - 1,by fun_prop⟩

def delay (f : C(I,C(N,Z))) : C(I,C(N,Z)) :=
  ⟨fun t => f (clip (clock t)),f.continuous.comp (clip_cont.comp clock.continuous)⟩

omit [CompactSpace N] [T2Space N] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
theorem delay_zero (f : C(I,C(N,Z))) : delay f 0 = f 0 :=
  congrArg f (Set.projIcc_of_le_left _ (by change 2*(0:ℝ)-1 ≤ 0; norm_num))

omit [CompactSpace N] [T2Space N] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] in
theorem delay_one (f : C(I,C(N,Z))) : delay f 1 = f 1 :=
  congrArg f (Set.projIcc_of_right_le _ (by change 1 ≤ 2*(1:ℝ)-1; norm_num))

theorem continuation (f : C(I,C(N,Z))) (h : ∀ t, IsEmbedding (f t))
    (m : C(↥((range (delay f 0))ᶜ),Angle)) :
    ∃ g : C(Complement (delay f),Angle), mAt (delay f) g 0 = m := by
  have out (x : ↥(Integral.collar f)) : x.val.2 ∉ range (delay f 0) := by
    have t : x.val.1 < -1/2 := x.property.2
    have hc : Track.clip x.val.1 = 0 := Set.projIcc_of_le_left _ (by linarith)
    rw [delay_zero,← hc]
    exact x.property.1.2
  let a : C(↥(Integral.collar f),Angle) := m.comp
    ⟨fun x => ⟨x.val.2,out x⟩,continuous_subtypeVal.snd.subtype_mk _⟩
  obtain ⟨c,hc,he⟩ := Integral.extend_winding f h a
  let A := {p : ℝ × Z | p.1 = -1}
  have ha : Integral.track f ∩ A ⊆ Integral.collar f := by
    rintro p ⟨hp,ht⟩
    refine ⟨hp,?_⟩
    change p.1 < -1/2
    rw [show p.1 = -1 from ht]
    norm_num
  obtain ⟨G,hG⟩ := Integral.realize_relative c hc a he (Integral.track_open f)
    (Integral.collar_open f) inter_subset_left A (isClosed_eq continuous_fst continuous_const) ha
  have ht (t : I) : clock t ∈ Ioo (-2:ℝ) 3 := by
    change -2 < 2*t.val-1 ∧ 2*t.val-1 < 3
    constructor <;> linarith [t.property.1,t.property.2]
  let i : C(Complement (delay f),↥(Integral.track f)) :=
    ⟨fun x => ⟨(clock x.val.1,x.val.2),ht x.val.1,x.property⟩,
      ((clock.continuous.comp continuous_subtypeVal.fst).prodMk
        continuous_subtypeVal.snd).subtype_mk _⟩
  refine ⟨G.comp i,ContinuousMap.ext fun x => ?_⟩
  exact hG (i ⟨(0,x.val),x.property⟩) (by change 2*(0:ℝ)-1 = -1; norm_num)

end
end WildKnot.ProductTrack
