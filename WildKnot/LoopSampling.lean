module

public import WildKnot.AngularAxis
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section

/-!
# A continuous sampling rule on the universal complement

The parameter is a continuous loop K and a point p outside its image.
There is no differentiability, rectifiability, or local flatness assumption.
Choose a positive time step smaller than any step on which the variation of
the difference vector can reach its initial norm. Clamp all times at one,
so that every sufficiently long finite list terminates in repeated copies
of the first vertex. The length can be bounded on a neighborhood.
-/

namespace WildKnot.Berry
open Set Filter Topology Metric unitInterval
noncomputable section

abbrev Pairs := Curves × (ℂ × ℝ)
def free (q : Pairs) : Prop := q.2 ∉ range q.1

def turn : C(I,Circle) :=
  ⟨fun u => Placement.param.symm (u.val : Angle),
    Placement.param.symm.continuous.comp ((AddCircle.continuous_mk' _).comp continuous_subtypeVal)⟩

theorem turn_end : turn 1 = turn 0 := by
  change Placement.param.symm ((1:ℝ) : Angle) = Placement.param.symm ((0:ℝ) : Angle)
  simp

def difference (q : Pairs) (t : I) := q.1 (turn t) - q.2

theorem difference_cont {X : Type*} [TopologicalSpace X] {f : X → Pairs} {g : X → I}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => difference (f x) (g x)) :=
  (hf.fst.eval (turn.continuous.comp hg)).sub hf.snd

theorem difference_ne {q : Pairs} (hq : free q) (t : I) : difference q t ≠ 0 :=
  fun h => hq ⟨_,sub_eq_zero.mp h⟩

/-- A closed set of bad upper bounds for the step size. -/
def bad : Set (Pairs × ℝ) := Prod.fst '' {z : (Pairs × ℝ) × I × I |
  dist z.2.2 z.2.1 ≤ z.1.2 ∧ ‖difference z.1.1 z.2.1‖ ≤
    dist (difference z.1.1 z.2.2) (difference z.1.1 z.2.1)}

theorem closed_bad : IsClosed bad := by
  apply isClosedMap_fst_of_compactSpace
  have h₁ := difference_cont (X := (Pairs × ℝ) × I × I) continuous_fst.fst continuous_snd.fst
  have h₂ := difference_cont (X := (Pairs × ℝ) × I × I) continuous_fst.fst continuous_snd.snd
  exact (isClosed_le (continuous_snd.snd.dist continuous_snd.fst) continuous_fst.snd).inter
    (isClosed_le h₁.norm (h₂.dist h₁))

theorem bad_nonempty : bad.Nonempty := by
  let q : Pairs := (0,0)
  exact ⟨(q,0),((q,0),0,0),⟨le_of_eq (dist_self _),by simp [difference,q]⟩,rfl⟩

theorem zero_good {q : Pairs} (h : free q) : (q,0) ∉ bad := by
  rintro ⟨⟨⟨q',a⟩,x,y⟩,⟨hd,hb⟩,he⟩
  change (q',a) = (q,0) at he
  cases he
  have e : y = x := dist_le_zero.mp hd
  subst y
  exact (difference_ne h x) (norm_le_zero_iff.mp (by simpa using hb))

def mesh (q : Pairs) : ℝ := infDist (q,0) bad / 2

theorem mesh_cont : Continuous mesh :=
  ((continuous_infDist_pt bad).comp (continuous_id.prodMk continuous_const)).div_const _

theorem mesh_pos {q : Pairs} (h : free q) : 0 < mesh q := by
  apply half_pos
  rw [← infDist_pos_iff_notMem_closure bad_nonempty,closed_bad.closure_eq]
  exact zero_good h

theorem close {q : Pairs} (h : free q) {u v : I} (hu : dist v u ≤ mesh q) :
    dist (difference q v) (difference q u) < ‖difference q u‖ := by
  by_contra! hb
  have hx : (q,mesh q) ∈ bad := ⟨((q,mesh q),u,v),⟨hu,hb⟩,rfl⟩
  have hd := infDist_le_dist_of_mem (x := (q,0)) hx
  have hp := mesh_pos h
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_zero_left,Real.norm_eq_abs,
    abs_of_pos hp] at hd
  unfold mesh at hd hp
  linarith

def time (n : ℕ) (q : Pairs) : I := projIcc 0 1 zero_le_one (n * mesh q)

theorem time_cont (n : ℕ) : Continuous (time n) :=
  (LipschitzWith.projIcc zero_le_one).continuous.comp (continuous_const.mul mesh_cont)

theorem time_zero (q : Pairs) : time 0 q = 0 := by
  simp [time]

theorem time_full {n : ℕ} {q : Pairs} (h : 1 ≤ n * mesh q) : time n q = 1 :=
  projIcc_of_right_le _ h

theorem time_dist {q : Pairs} (h : free q) (n : ℕ) :
    dist (time (n+1) q) (time n q) ≤ mesh q := by
  have hx := (LipschitzWith.projIcc zero_le_one).dist_le_mul
    (((n+1 : ℕ):ℝ) * mesh q) (n * mesh q)
  simpa [time,Real.dist_eq,add_mul,abs_of_pos (mesh_pos h)] using hx

def sample (n : ℕ) (q : Pairs) := difference q (time n q)
theorem sample_cont (n : ℕ) : Continuous (sample n) :=
  difference_cont continuous_id (time_cont n)

theorem consecutive {q : Pairs} (h : free q) (n : ℕ) :
    dist (sample (n+1) q) (sample n q) < ‖sample n q‖ := close h (time_dist h n)

theorem full {q : Pairs} {n : ℕ} (h : 1 ≤ n * mesh q) : sample n q = sample 0 q := by
  unfold sample difference
  rw [time_full h,time_zero,turn_end]

theorem uniform_end {q : Pairs} (h : free q) :
    ∃ N : ℕ, 0 < N ∧ ∀ᶠ p in 𝓝 q, 1 < N * mesh p := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / mesh q)
  have ht : 1 < N * mesh q := (div_lt_iff₀ (mesh_pos h)).mp hN
  have hn : 0 < N := Nat.pos_of_ne_zero (by intro e; norm_num [e] at ht)
  exact ⟨N,hn,((continuous_const.mul mesh_cont).tendsto q).eventually (lt_mem_nhds ht)⟩

end
end WildKnot.Berry
