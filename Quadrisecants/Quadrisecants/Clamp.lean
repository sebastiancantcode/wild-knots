import Quadrisecants.Height
import Mathlib.Topology.Order.Lattice

/-!
# A height extension with a prescribed displacement bound

Clamp the extended graph between the translates of the identity by a
continuous tolerance on the base. The tolerance may vanish on entire fibers.
The same pointwise estimate holds for the inverse, since the base is fixed.
-/

noncomputable section
namespace Quadrisecants.Clamp

open Set Height

section Scalar

variable {a b δ t u y z : ℝ}

/-- At old height `t`, limit the proposed new height `y` to the allowed band. -/
def value (δ t y : ℝ) : ℝ := max (t - δ) (min (t + δ) y)

theorem value_eq (h : |y - t| ≤ δ) : value δ t y = y := by
  obtain ⟨h₁, h₂⟩ := abs_le.mp h
  rw [value, min_eq_right (by linarith : y ≤ t + δ), max_eq_right (by linarith : t - δ ≤ y)]

theorem abs_value_sub_le (hδ : 0 ≤ δ) : |value δ t y - t| ≤ δ := by
  have hlo : t - δ ≤ value δ t y := le_max_left _ _
  have hhi : value δ t y ≤ t + δ := max_le (by linarith) (min_le_left _ _)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem value_mem_Icc (hδ : 0 ≤ δ) (ht : t ∈ Icc a b) (hy : y ∈ Icc a b) :
    value δ t y ∈ Icc a b := by
  have hlo := ht.1.trans (le_add_of_nonneg_right hδ)
  have hhi := (sub_le_self t hδ).trans ht.2
  exact ⟨(le_min hlo hy.1).trans (le_max_right _ _), max_le hhi ((min_le_right _ _).trans hy.2)⟩

/-- Both clipping bounds move strictly with the old height in a fixed fiber. -/
theorem value_lt_value (htu : t < u) (hyz : y < z) : value δ t y < value δ u z :=
  max_lt_max (sub_lt_sub_right htu δ) (min_lt_min (add_lt_add_left htu δ) hyz)

/-- With tolerance proportional to the radius, dividing the two physical
heights by that radius gives a uniform angular estimate. -/
theorem angular_bound {r : ℝ} (hr : 0 < r) (h : |y - t| ≤ δ * r) :
    |y / r - t / r| ≤ δ := by
  rw [← sub_div, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  exact h

end Scalar

variable {X : Type*} [MetricSpace X] [CompactSpace X] {a b : ℝ}

/-- Bundle a jointly continuous family of strictly increasing endpoint-fixing
height maps into a homeomorphism of the cylinder. -/
theorem homeomorph_of_fibers (hab : a ≤ b) {g : X × Segment a b → Segment a b}
    (hc : Continuous g) (hm : ∀ x : X, StrictMono (fun t => g (x,t)))
    (hlo : ∀ x : X, g (x, lower hab) = lower hab)
    (hhi : ∀ x : X, g (x, upper hab) = upper hab) :
    ∃ H : (X × Segment a b) ≃ₜ (X × Segment a b), ∀ z, H z = (z.1, g z) := by
  let F : X × Segment a b → X × Segment a b := fun z => (z.1, g z)
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨x,t⟩ ⟨x',u⟩ h
      have hx : x = x' := congrArg Prod.fst h
      subst x'
      exact Prod.ext rfl ((hm x).injective (congrArg Prod.snd h))
    · rintro ⟨x,y⟩
      let : PreconnectedSpace (Segment a b) := Subtype.preconnectedSpace isPreconnected_Icc
      have hcx : Continuous (fun t => (g (x,t) : ℝ)) :=
        (hc.comp (continuous_const.prodMk continuous_id)).subtype_val
      have hy : (y : ℝ) ∈ Icc (g (x,lower hab) : ℝ) (g (x,upper hab) : ℝ) := by
        rw [hlo, hhi]
        exact y.property
      obtain ⟨t, ht⟩ := intermediate_value_univ (lower hab) (upper hab) hcx hy
      exact ⟨(x,t), Prod.ext rfl (Subtype.ext ht)⟩
  let e := Equiv.ofBijective F hbij
  have he : Continuous (e : X × Segment a b → X × Segment a b) := continuous_fst.prodMk hc
  exact ⟨Continuous.homeoOfEquivCompactToT2 he, fun _ => rfl⟩

variable {δ : X → ℝ}

omit [CompactSpace X] in
/-- The inverse has the same displacement estimate at each base point. -/
theorem inverse_bound {H : (X × Segment a b) ≃ₜ (X × Segment a b)}
    (hbase : ∀ z, (H z).1 = z.1)
    (hb : ∀ z, |((H z).2 : ℝ) - z.2| ≤ δ z.1) :
    ∀ z, |((H.symm z).2 : ℝ) - z.2| ≤ δ z.1 := by
  intro z
  have hx := (hbase (H.symm z)).symm
  rw [H.apply_symm_apply] at hx
  have h := hb (H.symm z)
  rw [H.apply_symm_apply, hx, abs_sub_comm] at h
  exact h

variable {E : Set (X × Segment a b)} {f : E → Segment a b}

/-- Quantitative form of `Height.height_extension`. The given bound on the
partial data extends to the whole cylinder in both directions. -/
theorem height_extension (hab : a ≤ b) (hE : IsClosed E)
    (hf : Continuous f) (hm : FiberwiseStrictMono f)
    (hlo : ∀ x : X, (x, lower hab) ∈ E)
    (hhi : ∀ x : X, (x, upper hab) ∈ E)
    (hfixlo : ∀ x : X, f ⟨_, hlo x⟩ = lower hab)
    (hfixhi : ∀ x : X, f ⟨_, hhi x⟩ = upper hab)
    (hcδ : Continuous δ) (hδ : ∀ x, 0 ≤ δ x)
    (hb : ∀ d : E, |(f d : ℝ) - d.1.2| ≤ δ d.1.1) :
    ∃ H : (X × Segment a b) ≃ₜ (X × Segment a b),
      (∀ z, (H z).1 = z.1) ∧
      (∀ x : X, StrictMono (fun t => (H (x,t)).2)) ∧
      (∀ d : E, H d.1 = (d.1.1, f d)) ∧
      (∀ z, |((H z).2 : ℝ) - z.2| ≤ δ z.1) ∧
      (∀ z, |((H.symm z).2 : ℝ) - z.2| ≤ δ z.1) := by
  obtain ⟨G, _, hGm, hG⟩ := Height.height_extension hab hE hf hm hlo hhi hfixlo hfixhi
  let g : X × Segment a b → Segment a b := fun z =>
    ⟨value (δ z.1) z.2 (G z).2, value_mem_Icc (hδ z.1) z.2.property (G z).2.property⟩
  have hgc : Continuous g := by
    have ht : Continuous (fun z : X × Segment a b => (z.2 : ℝ)) := continuous_snd.subtype_val
    have hd : Continuous (fun z : X × Segment a b => δ z.1) := hcδ.comp continuous_fst
    exact ((ht.sub hd).sup ((ht.add hd).inf G.continuous.snd.subtype_val)).subtype_mk _
  have hgm (x : X) : StrictMono (fun t => g (x,t)) :=
    fun _ _ htu => value_lt_value (δ := δ x) htu (hGm x htu)
  have hgf (d : E) : g d.1 = f d := by
    apply Subtype.ext
    change value (δ d.1.1) d.1.2 (G d.1).2 = (f d : ℝ)
    rw [hG d]
    exact value_eq (hb d)
  obtain ⟨H, hH⟩ := homeomorph_of_fibers hab hgc hgm
    (fun x => (hgf ⟨_, hlo x⟩).trans (hfixlo x))
    (fun x => (hgf ⟨_, hhi x⟩).trans (hfixhi x))
  have hbase (z) : (H z).1 = z.1 := by rw [hH z]
  have hbound (z) : |((H z).2 : ℝ) - z.2| ≤ δ z.1 := by
    rw [hH z]
    exact abs_value_sub_le (hδ z.1)
  refine ⟨H, hbase, ?_, ?_, hbound, inverse_bound hbase hbound⟩
  · intro x t u htu
    change (H (x,t)).2 < (H (x,u)).2
    rw [hH, hH]
    exact hgm x htu
  · intro d
    rw [hH, hgf d]

end Quadrisecants.Clamp
