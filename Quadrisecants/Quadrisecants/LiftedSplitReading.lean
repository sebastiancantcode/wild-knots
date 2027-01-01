import Quadrisecants.LiftedSplitRule
import Mathlib.Tactic.Group

/-!
# Reading paths after rounding

On a fine grid a short subpath and the walk between its rounded endpoints
lie together in a convex subset. Compare the two values using straight
connectors at the endpoints.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set Metric Filter unitInterval
noncomputable section

variable {H : Type*} [Group H] {U : Set Space} {x y : Space} {p : Path x y}
  {n : ℕ} {a b : I} {w : Word}

def Near (n : ℕ) (U : Set Space) (p : Path x y) : Prop :=
  ∀ t, ∃ D : Set Space, Convex ℝ D ∧ D ⊆ U ∧ ∀ q, p t ∈ cell n q → cell n q ⊆ D

theorem near_eventually (op : IsOpen U) (hp : range p ⊆ U) :
    ∀ᶠ n in atTop, Near n U p := by
  obtain ⟨δ,hd,h⟩ := lebesgue_number_lemma_of_metric (isCompact_range p.continuous)
    (fun _ : Unit => op) (show range p ⊆ ⋃ _ : Unit, U from
      fun _ h => mem_iUnion.mpr ⟨(),hp h⟩)
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one hd (by norm_num : (1:ℝ)/2 < 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro t
  obtain ⟨_,sub⟩ := h _ (mem_range_self t)
  refine ⟨ball (p t) δ, convex_ball _ _, sub, fun q hq z hz =>
    mem_ball.mpr ((cell_dist hz hq).trans_lt ?_)⟩
  have e := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hn).trans_lt hN
  simpa only [div_pow,one_pow] using e

theorem Traces.in_group (h : Traces n p a b w) (near : Near n U p)
    (A : Subgroup Word) (ok : ∀ e, edgeCell n e ⊆ U → FreeGroup.of e ∈ A) : w ∈ A := by
  induction h with
  | join _ _ ih ik => exact A.mul_mem ih ik
  | short a b le t sub =>
    obtain ⟨D,_,hu,hc⟩ := near t
    have hb := (hc _ (mem_anchor n (p t))).trans hu
    apply walk_induction (P := fun _ _ w => w ∈ A)
      (star_vert (sub a (left_mem_Icc.mpr le))) (star_vert (sub b (right_mem_Icc.mpr le)))
    · exact fun _ _ => A.one_mem
    · intro i q hq hr
      exact ok _ ((Set.Icc_subset_Icc (vertex_vert (n := n) hq).1
        (vertex_vert (n := n) hr).2).trans hb)
    · exact fun _ _ _ => A.inv_mem
    · exact fun _ _ _ _ _ => A.mul_mem

def bridge (n : ℕ) (x : Space) := line x (vertex n (locate n x))

theorem bridge_inside (near : Near n U p) (t : I) (s : I) : bridge n (p t) s ∈ U := by
  obtain ⟨D,cv,sub,hc⟩ := near t
  have h := hc _ (mem_locate n (p t))
  exact sub (line_mem cv (h (mem_locate n _)) (h (vertex_vert (by
    exact ⟨Or.inl rfl,Or.inl rfl,Or.inl rfl⟩))) s)

theorem Traces.read (h : Traces n p a b w) (near : Near n U p) (hp : range p ⊆ U)
    (R : Rule U H) :
    R.read (p.subpath a b).toContinuousMap =
      R.read (bridge n (p a)) * FreeGroup.lift (R.edge n) w * (R.read (bridge n (p b)))⁻¹ := by
  induction h with
  | join h k ih ik =>
    rw [← R.split p hp, ih, ik, map_mul]
    group
  | short a b le t sub =>
    obtain ⟨D,cv,hu,hc⟩ := near t
    have mem (i) (hi : i ∈ Icc a b) : p i ∈ D :=
      hc _ (interior_subset (sub i hi) _ (mem_locate n (p i))) (mem_locate n _)
    have hv := hc _ (mem_anchor n (p t))
    have ha := star_vert (sub a (left_mem_Icc.mpr le))
    have hb := star_vert (sub b (right_mem_Icc.mpr le))
    obtain ⟨d,hd⟩ := R.convex _ cv hu
    have path (i : I) : p.subpath a b i ∈ D := by
      have e : p.subpath a b i ∈ range (p.subpath a b) := mem_range_self _
      rw [Path.range_subpath_of_le _ _ _ le] at e
      obtain ⟨j,hj,hji⟩ := e
      rw [← hji]
      exact mem j hj
    rw [hd _ path]
    change Rule.Exact R d D at hd
    simp only [Path.coe_toContinuousMap, Path.source, Path.target, bridge, jump]
    rw [hd.line_eq cv (mem a (left_mem_Icc.mpr le)) (hv (vertex_vert ha)),
      hd.line_eq cv (mem b (right_mem_Icc.mpr le)) (hv (vertex_vert hb)),
      hd.walk_eq cv hv ha hb]
    group

def adjusted (R : Rule U H) (n : ℕ) (c : H) (e : Edge) := c * R.edge n e * c⁻¹

theorem lift_adjusted (R : Rule U H) (n : ℕ) (c : H) (w : Word) :
    FreeGroup.lift (adjusted R n c) w = c * FreeGroup.lift (R.edge n) w * c⁻¹ := by
  have e : FreeGroup.lift (adjusted R n c) =
      (MulAut.conj c).toMonoidHom.comp (FreeGroup.lift (R.edge n)) := by
    apply FreeGroup.ext_hom
    intro a
    rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
    rfl
  rw [e]
  rfl

theorem adjusted_square (R : Rule U H) (n : ℕ) (c : H) (f : Face)
    (hf : faceCell n f ⊆ U) : Square (adjusted R n c) f := by
  rw [Square, lift_adjusted, lift_adjusted, show FreeGroup.lift (R.edge n) (first f) =
    FreeGroup.lift (R.edge n) (second f) from R.square n f hf]

theorem trace_read (R : Rule U H) {p : Path x x} (hp : range p ⊆ U) (near : Near n U p) :
    FreeGroup.lift (adjusted R n (R.read (bridge n x))) (trace n p) =
      R.read p.toContinuousMap := by
  have e := (trace_spec n p).read near hp R
  rw [Path.subpath_zero_one] at e
  change R.read p.toContinuousMap = _ at e
  rw [Path.source, Path.target] at e
  exact (lift_adjusted _ _ _ _).trans e.symm

end
end Quadrisecants.LiftedSplit.Grid.Twist
