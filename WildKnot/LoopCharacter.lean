module

public import WildKnot.LoopMesh
public import WildKnot.Berry

@[expose] public section

/-!
# A circle-valued function on the universal complement

Take a trace of the ordered product of the line projections of the
difference vectors. Each loop has a finite sampling, and the locally
constant choice of a sufficiently long list computes the same function.
Normalization gives a continuous angle jointly in the loop and the
point. Identifying its meridional winding is a separate calculation.
-/

namespace WildKnot.Berry
open Set Filter Topology
noncomputable section

def value (q : Pairs) := amplitude (vertices (count q) q)

variable {q : Pairs} {n m : ℕ}

theorem stable (h : free q) (hn : 1 ≤ n * mesh q) (hm : n ≤ m) :
    amplitude (vertices m q) = amplitude (vertices n q) := by
  induction m,hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    obtain ⟨l,hl,hl'⟩ := duplicate h (full_mono h hn hk)
    rw [hl',amplitude_tail,← hl,ih]

theorem value_eq (h : free q) (hn : 1 ≤ n * mesh q) :
    value q = amplitude (vertices n q) := by
  rcases le_total n (count q) with hn'|hn'
  · exact stable h hn hn'
  · exact (stable h (count_spec h) hn').symm

theorem value_ne (h : free q) : value q ≠ 0 := by
  obtain ⟨k,hk⟩ := closed_list
    (Nat.pos_of_ne_zero (show count q ≠ 0 by
      intro he; have := count_spec h; norm_num [he] at this)) (count_spec h)
  unfold value
  have ha := chain h (count q)
  rw [hk] at ha ⊢
  exact amplitude_nonzero (difference_ne h _) ha

theorem value_cont (h : free q) : ContinuousAt value q := by
  obtain ⟨N,_,hN⟩ := uniform_end h
  have hc : ContinuousAt (fun p => amplitude (vertices N p)) q :=
    continuousAt_amplitude _ sample (fun k _ => (sample_cont k).continuousAt)
      (fun k _ => difference_ne h (time k q))
  apply hc.congr
  filter_upwards [hN,open_free.eventually_mem h] with p hp hf
  exact (value_eq hf hp.le).symm

def angle (q : Pairs) : Angle := Placement.param (AngularAxis.direction (value q))

theorem angle_cont (h : free q) : ContinuousAt angle q :=
  Placement.param.continuous.continuousAt.comp
    ((AngularAxis.dir_cont (value_ne h)).comp (value_cont h))

def character : C({q : Pairs // free q}, Angle) :=
  ⟨fun q => angle q,continuous_iff_continuousAt.mpr fun q =>
    (angle_cont q.property).comp continuousAt_subtypeVal⟩

/-- The angle is defined for an arbitrary continuous parametrization, even
one that is not injective. -/
def onComplement (K : Curves) : C(↥(range K)ᶜ,Angle) where
  toFun x := angle (K,x.val)
  continuous_toFun := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (angle_cont (q := (K,x.val)) x.property).comp_of_eq
      (continuous_const.prodMk continuous_subtypeVal).continuousAt rfl

end
end WildKnot.Berry
