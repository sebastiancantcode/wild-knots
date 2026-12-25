module

public import WildKnot.GraphComponents
public import WildKnot.GraphDeck

@[expose] public section

/-!
# From duality of the strict cuts to meridian cancellation

The rational relative homology in a cut is the quotient of finite relative
cycles in that cut by boundaries in the same cut. We isolate the geometric
input in `Skeleton.GraphDuality`. It identifies these groups with the compact
support groups of the open intervals on the lifted parameter line, compatibly
with inclusion of cuts and positive deck translation. No controlled filling
or assertion about a global deck action is part of that input.
-/

namespace WildKnot.Deck
open GraphComponents
noncomputable section

variable {ι κ J : Type} {r : ℕ} {w : ι → ℝ} {v : κ → ℝ} {u : J → ℝ}

namespace Strict

/-- Strict cuts are open. In particular a simplex touching the level is omitted. -/
def above (r : ℕ) (v : κ → ℝ) (a : ℝ) : Submodule ℚ (Chain κ) where
  carrier := {z | ∀ p ∈ z.support, a < ht r v p}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro x y hx hy p hp
    exact (Finset.mem_union.mp (Finsupp.support_add hp)).elim (hx p) (hy p)
  smul_mem' := fun _ _ hx p hp => hx p (Finsupp.support_smul hp)

theorem high {a : ℝ} {z : Chain κ} (h : z ∈ above r v a) : High r v a z :=
  fun p hp => (h p hp).le

theorem down {a b : ℝ} (h : b ≤ a) : above r v a ≤ above r v b :=
  fun _ hz p hp => h.trans_lt (hz p hp)

theorem translated {a : ℝ} {z : Chain κ} (h : z ∈ above r v a) :
    translate 1 z ∈ above r v a := by
  by_cases hz : z.support.Nonempty
  · obtain ⟨p,hp,hm⟩ := z.support.exists_min_image (ht r v) hz
    have hh : High r v (ht r v p) z := hm
    intro q hq
    exact lt_of_lt_of_le (lt_of_lt_of_le (h p hp) (by simp : ht r v p ≤ ht r v p + (r : ℝ) * (↑(1 : ℤ))))
      (hh.translate 1 q hq)
  · have he : z = 0 := by simpa [Finset.not_nonempty_iff_eq_empty] using hz
    rw [he,map_zero]
    exact Submodule.zero_mem _

variable (d : Matrix r w v 0) (b : Matrix r v u 0)

/-- Cycles in the strict cut. -/
def cycles (a : ℝ) := above r v a ⊓ LinearMap.ker b.act

/-- Boundaries using only chains in that same cut. -/
def boundaries (a : ℝ) := ((above r w a).map d.act).comap (cycles b a).subtype

abbrev Homology (a : ℝ) := ↥(cycles b a) ⧸ boundaries d b a

abbrev cls {a : ℝ} (z : cycles b a) : Homology d b a :=
  Submodule.Quotient.mk z

theorem cls_zero {a : ℝ} (z : cycles b a) :
    cls d b z = 0 ↔ ∃ y ∈ above r w a, d.act y = z.val :=
  Submodule.Quotient.mk_eq_zero (boundaries d b a)

theorem cls_eq {a : ℝ} (z z' : cycles b a) :
    cls d b z = cls d b z' ↔ ∃ y ∈ above r w a, d.act y = z.val - z'.val :=
  Submodule.Quotient.eq (boundaries d b a)

/-- Same cycle, viewed in a larger cut. -/
def includeCycle {a a' : ℝ} (ha : a' ≤ a) (z : cycles b a) : cycles b a' :=
  ⟨z.val,down ha z.property.1,z.property.2⟩

/-- Positive translation of an actual cycle in a cut. -/
def shiftCycle {a : ℝ} (z : cycles b a) : cycles b a :=
  ⟨translate 1 z.val,translated z.property.1,by
    change b.act (translate 1 z.val) = 0
    have hz : b.act z.val = 0 := z.property.2
    rw [b.equivariant,hz,map_zero]⟩

theorem vanish_cut (he : ∀ a, Subsingleton (Homology d b a)) : Cut d b := by
  intro a z hz ha
  let Z : cycles b a := ⟨z,ha,hz⟩
  obtain ⟨y,hy,eq⟩ := (cls_zero d b Z).mp ((he a).elim _ _)
  exact ⟨y,eq,(high hy).weaken (by linarith)⟩

end Strict

namespace Skeleton

/-- The transported relative homology calculation for the ball-and-tube
decomposition. The heights in the skeleton are multiplied by the exponent,
so its level a corresponds to the geometric level a/r. The first homology
coordinates are natural on representatives for both inclusions and deck
translation. The geometric assertion of Alexander duality itself is an input. -/
structure GraphDuality (D : Skeleton r) (x : ℝ → ℝ)
    (period : ∀ u, x (u + 1) = x u + 1) where
  zero : ∀ a, Subsingleton (Strict.Homology D.d₁ (Deck.zero r D.w₀ emptyWeight 0) a)
  two : ∀ a, Subsingleton (Strict.Homology D.d₃ D.d₂ a)
  meridian : ∀ a, Strict.Homology D.d₂ D.d₁ a ≃ₗ[ℚ] Charges x (a / r)
  lowering : ∀ {a b : ℝ} (h : b ≤ a) (z : Strict.cycles D.d₁ a),
    meridian b (Strict.cls D.d₂ D.d₁ (Strict.includeCycle D.d₁ h z)) =
      descend x (div_le_div_of_nonneg_right h (Nat.cast_nonneg r))
        (meridian a (Strict.cls D.d₂ D.d₁ z))
  deck : ∀ {a} (z : Strict.cycles D.d₁ a),
    meridian a (Strict.cls D.d₂ D.d₁ (Strict.shiftCycle D.d₁ z)) =
      pushed period (a / r) (meridian a (Strict.cls D.d₂ D.d₁ z))

namespace GraphDuality

variable {D : Skeleton r} {x : ℝ → ℝ} {period : ∀ u, x (u + 1) = x u + 1}
    (A : D.GraphDuality x period) {η : ℝ}
include A

/-- In a lower strict cut the two classes agree. The proof uses the component
of the open ray and augmentation, even for knots with infinitely many returns. -/
theorem lower_eq (hx : ∀ t, |x t - t| < η) {a b : ℝ} (h : b ≤ a)
    (hgap : b / r + 2 * η ≤ a / r) (z : Strict.cycles D.d₁ a) :
    Strict.cls D.d₂ D.d₁ (Strict.includeCycle D.d₁ h z) =
    Strict.cls D.d₂ D.d₁ (Strict.includeCycle D.d₁ h (Strict.shiftCycle D.d₁ z)) := by
  apply (A.meridian b).injective
  rw [A.lowering,A.lowering,A.deck,← sub_eq_zero,← map_sub]
  exact GraphComponents.cancel hx period hgap _ _

/-- The two-unit lowering costs at most 2/32 in valuation. -/
theorem graphCut (hr : 0 < r) (hx : ∀ t, |x t - t| < η) (hη : (r : ℝ) * η ≤ 1/32) :
    GraphCut D.d₂ D.d₁ := by
  intro a z hz ha
  let Z : Strict.cycles D.d₁ a := ⟨z,ha,hz⟩
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hgap : (a - 2/32) / r + 2 * η ≤ a / r := by
    rw [← le_sub_iff_add_le',← sub_div]
    apply (le_div_iff₀ hp).mpr
    linarith
  have h := A.lower_eq hx (by linarith : a - 2 / 32 ≤ a) hgap Z
  obtain ⟨y,hy,eq⟩ := (Strict.cls_eq _ _ _ _).mp h
  exact ⟨y,eq,(Strict.high hy).weaken (by linarith)⟩

theorem graphCuts (hr : 0 < r) (hx : ∀ t, |x t - t| < η) (hη : (r : ℝ) * η ≤ 1/32) :
    D.GraphCuts where
  c₀ := Strict.vanish_cut _ _ A.zero
  c₁ := A.graphCut hr hx hη
  c₂ := Strict.vanish_cut _ _ A.two

end GraphDuality
end Skeleton
end
end WildKnot.Deck
