module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The cyclic lift in product coordinates

Write a winding-one pattern as u ↦ (u + f(u), z(u)), with f real-valued.
The formula for the lifted curve parametrizes the entire inverse image.
The transverse space Z is arbitrary. It can be a closed disk.
-/

open Topology Set

namespace WildKnot

abbrev Angle := AddCircle (1 : ℝ)

namespace Lift

variable {Z : Type*} [TopologicalSpace Z]
noncomputable section

def base (f : C(Angle, ℝ)) (z : C(Angle, Z)) (u : Angle) : Angle × Z :=
  (u + (f u : Angle), z u)

def angle (f : C(Angle, ℝ)) (r : ℕ) (u : Angle) : Angle :=
  u + ((f (r • u) / (r : ℝ) : ℝ) : Angle)

def curve (f : C(Angle, ℝ)) (z : C(Angle, Z)) (r : ℕ) (u : Angle) : Angle × Z :=
  (angle f r u, z (r • u))

def cover (r : ℕ) (p : Angle × Z) : Angle × Z := (r • p.1, p.2)

variable (f : C(Angle, ℝ)) (z : C(Angle, Z)) {r : ℕ}

theorem continuous (r : ℕ) : Continuous (curve f z r) := by
  have h : Continuous (fun u : Angle => r • u) := continuous_id.nsmul r
  exact (continuous_id.add ((AddCircle.continuous_mk' _).comp
    ((f.continuous.comp h).div_const _))).prodMk (z.continuous.comp h)

theorem cancel (hr : 0 < r) (x : ℝ) : r • ((x / (r : ℝ) : ℝ) : Angle) = (x : Angle) := by
  have hn : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hn]

theorem projects (hr : 0 < r) (u : Angle) :
    cover r (curve f z r u) = base f z (r • u) := by
  simp only [cover, curve, angle, smul_add, cancel hr, base]

theorem full_preimage (hr : 0 < r) :
    range (curve f z r) = cover r ⁻¹' range (base f z) := by
  ext ⟨a,b⟩
  constructor
  · rintro ⟨u,h⟩
    exact ⟨r • u, (projects f z hr u).symm.trans (congrArg (cover r) h)⟩
  · rintro ⟨u,h⟩
    have ha : u + (f u : Angle) = r • a := congrArg Prod.fst h
    have hb : z u = b := congrArg Prod.snd h
    let x : Angle := ((f u / (r : ℝ) : ℝ) : Angle)
    have hx : r • (a-x) = u := by
      rw [smul_sub, ← ha, show r • x = (f u : Angle) from cancel hr (f u), add_sub_cancel_right]
    refine ⟨a-x,?_⟩
    simp only [curve, angle, hx, hb]
    exact Prod.ext (sub_add_cancel a x) rfl

theorem embeds [T2Space Z] (h : IsEmbedding (base f z)) (hr : 0 < r) :
    IsEmbedding (curve f z r) := by
  apply IsClosedEmbedding.isEmbedding
  apply (continuous f z r).isClosedEmbedding
  intro u v he
  have hp := congrArg (cover r) he
  rw [projects f z hr, projects f z hr] at hp
  have eq := h.injective hp
  have h₁ : angle f r u = angle f r v := congrArg Prod.fst he
  rw [angle, angle, eq] at h₁
  exact add_right_cancel h₁

theorem displacement (r : ℕ) (u : Angle) :
    dist (angle f r u) u ≤ ‖f (r • u)‖ / (r : ℝ) := by
  rw [angle, dist_eq_norm, add_sub_cancel_left]
  have h : ‖((f (r • u) / (r : ℝ) : ℝ) : Angle)‖ ≤ ‖f (r • u) / (r : ℝ)‖ :=
    QuotientAddGroup.norm_mk_le_norm
  simpa [norm_div] using h

theorem small (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℕ, n < r ∧ ∀ u, dist (angle f r u) u < δ := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn f.continuous.continuousOn
  obtain ⟨r,hr⟩ := exists_nat_gt (max (n : ℝ) (C / δ))
  have hn : n < r := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hr)
  have hpos : (0 : ℝ) < r := by exact_mod_cast (Nat.zero_le n).trans_lt hn
  have hc : C < r * δ := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hr)
  refine ⟨r,hn,fun u => (displacement f r u).trans_lt ((div_lt_iff₀ hpos).mpr ?_)⟩
  rw [mul_comm]
  exact (hC _ (mem_univ _)).trans_lt hc

end
end Lift
end WildKnot
