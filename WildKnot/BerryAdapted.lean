module

public import WildKnot.BerryRows

@[expose] public section

/-!
# Independence of the sampling on compact test families

A test family consists of continuous loops together with moving observation
points off those loops. A finite list of continuous interior times is
adapted if directions are pairwise nonantipodal on every closed piece.
The angle obtained from those times is homotopic to the universal Berry
character, including when some cuts coincide.
-/

namespace WildKnot.Berry
open Set unitInterval Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X]

def readCuts (l : List C(X,I)) (x : X) : List I := l.map (fun c => c x)

def AdaptedCuts (F : C(X,Pairs)) (l : List C(X,I)) : Prop :=
  ∀ x, (0 :: readCuts l x ++ [1]).IsChain (Adapted (F x))

/-- Convert the trace to its argument measured in turns. -/
def argument (z : ℂ) := Placement.param (AngularAxis.direction z)

theorem continuousAt_argument {z : ℂ} (h : z ≠ 0) : ContinuousAt argument z :=
  Placement.param.continuous.continuousAt.comp (AngularAxis.dir_cont h)

def adaptedValue (F : C(X,Pairs)) (l : List C(X,I)) (x : X) : ℂ :=
  amplitude ((0 :: readCuts l x ++ [1]).map (difference (F x)))

namespace Rows

variable (n : ℕ) (F : C(X,Pairs)) (h : ∀ x, free (F x))

include h in
theorem row_cont (s a b : C(X,I)) :
    Continuous (fun x => ordered (row n (F x) (s x) (a x) (b x))) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply continuousAt_ordered (List.range (n+1))
    (fun i x => node (F x) (s x) (a x) (b x) i)
  · intro i _
    have hc := time_cont i
    unfold node
    apply Continuous.continuousAt
    apply difference_cont F.continuous
    unfold clip
    fun_prop
  · exact fun i _ => difference_ne (h p) _

include h in
theorem rows_cont (s a : C(X,I)) (l : List C(X,I)) :
    Continuous (fun x => ordered (rows n (F x) (s x) (a x) (readCuts l x))) := by
  induction l generalizing a with
  | nil =>
    simp only [readCuts,List.map_nil,rows,ordered_cons,ordered_nil,mul_one]
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (continuousAt_project (difference_ne (h p) (a p))).comp_of_eq
      (difference_cont F.continuous a.continuous).continuousAt rfl
  | cons b l ih =>
    simp only [readCuts,List.map_cons,rows,ordered_append]
    exact (row_cont n F h s a b).mul (ih b)

include h in
theorem angle_cont (s : C(X,I)) (l : List C(X,I))
    (hn : ∀ x, 1 ≤ n * mesh (F x))
    (hs : ∀ x, (0 :: readCuts l x ++ [1]).IsChain (Safe (F x) (s x))) :
    Continuous (fun x => argument (amplitude (rows n (F x) (s x) 0 (readCuts l x ++ [1])))) := by
  have hc : Continuous (fun x => ordered (rows n (F x) (s x) 0 (readCuts l x ++ [1]))) := by
    have he (x : X) : readCuts (l ++ [ContinuousMap.const X 1]) x = readCuts l x ++ [1] := by
      rw [readCuts,List.map_append]
      rfl
    convert rows_cont n F h s (ContinuousMap.const X 0) (l ++ [ContinuousMap.const X 1]) using 1
    funext x
    rw [he]
    rfl
  apply continuous_iff_continuousAt.mpr
  intro x
  exact (continuousAt_argument (nonzero (h x) (hn x) (hs x))).comp_of_eq hc.matrix_trace.continuousAt rfl

def moving (l : List C(X,I)) : List C(I × X,I) :=
  l.map (fun c => ⟨fun p => move p.1 (c p.2), by unfold move; fun_prop⟩)

def fixed (l : List C(X,I)) : List C(I × X,I) := l.map (fun c => c.comp ContinuousMap.snd)

theorem moving_eval (l : List C(X,I)) (p : I × X) :
    readCuts (moving l) p = (readCuts l p.2).map (move p.1) := by
  rw [readCuts,moving,List.map_map,readCuts,List.map_map]
  rfl

theorem fixed_eval (l : List C(X,I)) (p : I × X) :
    readCuts (fixed l) p = readCuts l p.2 := by
  rw [readCuts,fixed,List.map_map]
  rfl

variable (l : List C(X,I)) (hn : ∀ x, 1 ≤ n * mesh (F x)) (hl : AdaptedCuts F l)

include h hn hl in
theorem initial_cont : Continuous (fun p : I × X => argument (amplitude
    (rows n (F p.2) 0 0 ((readCuts l p.2).map (move p.1) ++ [1])))) := by
  have hs (p : I × X) :
      (0 :: readCuts (moving l) p ++ [1]).IsChain (Safe (F p.2) 0) := by
    rw [moving_eval]
    exact moving_safe p.1 (hl p.2)
  simpa only [moving_eval,ContinuousMap.comp_apply,ContinuousMap.snd_apply,
    ContinuousMap.const_apply] using angle_cont n (F.comp ContinuousMap.snd) (fun p => h p.2)
      (ContinuousMap.const _ 0) (moving l) (fun p => hn p.2) hs

include h hn hl in
theorem final_cont : Continuous (fun p : I × X => argument (amplitude
    (rows n (F p.2) p.1 0 (readCuts l p.2 ++ [1])))) := by
  have hs (p : I × X) :
      (0 :: readCuts (fixed l) p ++ [1]).IsChain (Safe (F p.2) p.1) := by
    rw [fixed_eval]
    exact shrinking_safe p.1 (hl p.2)
  simpa only [fixed_eval,ContinuousMap.comp_apply,ContinuousMap.snd_apply,
    ContinuousMap.fst_apply] using angle_cont n (F.comp ContinuousMap.snd) (fun p => h p.2)
      ContinuousMap.fst (fixed l) (fun p => hn p.2) hs

end Rows

variable (F : C(X,Pairs)) (h : ∀ x, free (F x)) (l : List C(X,I)) (hl : AdaptedCuts F l)

include h hl in
theorem adaptedValue_ne (x : X) : adaptedValue F l x ≠ 0 := by
  have hn := Rows.nonzero (h x) (count_spec (h x)) (Rows.shrinking_safe 1 (hl x))
  unfold amplitude at hn
  rw [Rows.collapsed] at hn
  exact hn

include h in
theorem adaptedValue_cont : Continuous (adaptedValue F l) := by
  have he (x : X) : adaptedValue F l x = amplitude
      (((ContinuousMap.const X 0 :: l) ++ [ContinuousMap.const X 1]).map
        (fun c : C(X,I) => difference (F x) (c x))) := by
    unfold adaptedValue readCuts
    rw [List.map_append,List.map_append,List.map_cons,List.map_cons,List.map_map]
    rfl
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [show adaptedValue F l = _ from funext he]
  exact continuousAt_amplitude _ (fun (c : C(X,I)) x => difference (F x) (c x))
    (fun c _ => (difference_cont F.continuous c.continuous).continuousAt)
    (fun _ _ => difference_ne (h x) _)

def familyAngle (F : C(X,Pairs)) (h : ∀ x, free (F x)) : C(X,Angle) :=
  ⟨fun x => angle (F x),continuous_iff_continuousAt.mpr fun x =>
    (angle_cont (h x)).comp F.continuous.continuousAt⟩

def adaptedAngle (F : C(X,Pairs)) (h : ∀ x, free (F x))
    (l : List C(X,I)) (hl : AdaptedCuts F l) : C(X,Angle) :=
  ⟨fun x => argument (adaptedValue F l x),continuous_iff_continuousAt.mpr fun x =>
    (continuousAt_argument (adaptedValue_ne F h l hl x)).comp_of_eq
      (adaptedValue_cont F h l).continuousAt rfl⟩

/-- The construction with a specified common bound on the fine sample count. -/
def adapted_homotopy_of_bound (F : C(X,Pairs)) (h : ∀ x, free (F x))
    (l : List C(X,I)) (hl : AdaptedCuts F l) (n : ℕ) (hn : ∀ x, 1 ≤ n * mesh (F x)) :
    (familyAngle F h).Homotopy (adaptedAngle F h l hl) := by
  let middle : C(X,Angle) := ⟨fun x =>
      argument (amplitude (Rows.rows n (F x) 0 0 (readCuts l x ++ [1]))),
    Rows.angle_cont n F h (ContinuousMap.const X 0) l hn (fun x => Rows.shrinking_safe 0 (hl x))⟩
  let first : (familyAngle F h).Homotopy middle := {
    toFun := fun p => argument (amplitude
      (Rows.rows n (F p.2) 0 0 ((readCuts l p.2).map (Rows.move p.1) ++ [1])))
    continuous_toFun := Rows.initial_cont n F h l hn hl
    map_zero_left := fun x => congrArg argument (Rows.start _ (h x) (hn x))
    map_one_left := by
      intro x
      have e : Rows.move 1 = id := funext Rows.move_one
      change argument (amplitude
        (Rows.rows n (F x) 0 0 ((readCuts l x).map (Rows.move 1) ++ [1]))) = _
      rw [e,List.map_id]
      rfl }
  let second : middle.Homotopy (adaptedAngle F h l hl) := {
    toFun := fun p => argument (amplitude
      (Rows.rows n (F p.2) p.1 0 (readCuts l p.2 ++ [1])))
    continuous_toFun := Rows.final_cont n F h l hn hl
    map_zero_left := fun _ => rfl
    map_one_left := fun x =>
      congrArg (fun m : Mat => argument m.trace) (Rows.collapsed (n := n) (q := F x)
        0 (readCuts l x ++ [1])) }
  exact first.trans second

include h in
theorem common_bound [CompactSpace X] : ∃ n : ℕ, ∀ x, 1 ≤ n * mesh (F x) := by
  cases isEmpty_or_nonempty X with
  | inl he => exact ⟨0,fun x => (he.false x).elim⟩
  | inr =>
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (mesh_cont.comp F.continuous).continuousOn
    refine ⟨count (F x),fun y => (count_spec (h x)).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hx (mem_univ y)) (Nat.cast_nonneg _)

/-- On a compact test family the character can be computed up to homotopy
using any continuous adapted partition. -/
def adapted_homotopy [CompactSpace X] (F : C(X,Pairs)) (h : ∀ x, free (F x))
    (l : List C(X,I)) (hl : AdaptedCuts F l) :
    (familyAngle F h).Homotopy (adaptedAngle F h l hl) :=
  adapted_homotopy_of_bound F h l hl (common_bound F h).choose (common_bound F h).choose_spec

end
end WildKnot.Berry
