module

public import WildKnot.Cut
public import WildKnot.Contraction
public import Mathlib.Topology.Connected.TotallyDisconnected

@[expose] public section

/-!
# The component calculation for a graph in the boundary

A strict superlevel set on the parameter line of the lifted knot need not
have finitely many components. Its map to a slightly larger superlevel set
factors through an open ray in that set. Consequently the map on the free
rational vector spaces on components factors through augmentation. This
kills the difference of any vector and its translate, without any bound on
the number of components and without choosing a regular height.
-/

open Set Topology

namespace WildKnot.GraphComponents
noncomputable section

/-- Parameters strictly above a given height. -/
def cut (x : ℝ → ℝ) (a : ℝ) : Set ℝ := {u | a < x u}

variable {x : ℝ → ℝ} {a b η : ℝ}

theorem open_cut (hx : Continuous x) (a : ℝ) : IsOpen (cut x a) :=
  isOpen_lt continuous_const hx

/-- The cut components are those of the actual subspace of the parameter line. -/
abbrev Components (x : ℝ → ℝ) (a : ℝ) := ConnectedComponents ↥(cut x a)

/-- Orienting all intervals by increasing parameter gives one coordinate per component. -/
abbrev Charges (x : ℝ → ℝ) (a : ℝ) := Components x a →₀ ℚ

theorem cut_mono (x : ℝ → ℝ) (h : b ≤ a) : cut x a ⊆ cut x b :=
  fun _ hu => lt_of_le_of_lt h hu

/-- Send a cut component to the larger component containing it. -/
def lower (x : ℝ → ℝ) (h : b ≤ a) : Components x a → Components x b :=
  (continuous_inclusion (cut_mono x h)).connectedComponentsMap

theorem ray_factor (hx : ∀ u, |x u - u| < η) (hab : b + 2 * η ≤ a) :
    cut x a ⊆ Ioi (a - η) ∧ Ioi (a - η) ⊆ cut x b := by
  constructor
  · intro u hu
    change a < x u at hu
    change a - η < u
    linarith [(abs_lt.mp (hx u)).2]
  · intro u hu
    change a - η < u at hu
    change b < x u
    linarith [(abs_lt.mp (hx u)).1]

theorem lower_constant (hx : ∀ u, |x u - u| < η) (hab : b + 2 * η ≤ a)
    (h : b ≤ a) (i j : Components x a) : lower x h i = lower x h j := by
  obtain ⟨h₁,h₂⟩ := ray_factor hx hab
  obtain ⟨u,rfl⟩ := ConnectedComponents.surjective_coe i
  obtain ⟨v,rfl⟩ := ConnectedComponents.surjective_coe j
  let : PreconnectedSpace ↥(Ioi (a - η)) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have hi : (ConnectedComponents.mk (inclusion h₁ u)) =
      ConnectedComponents.mk (inclusion h₁ v) := Subsingleton.elim _ _
  exact congrArg (continuous_inclusion h₂).connectedComponentsMap hi

/-- Extension by zero on the direct sum of oriented interval classes. -/
def descend (x : ℝ → ℝ) (h : b ≤ a) : Charges x a →ₗ[ℚ] Charges x b :=
  Finsupp.lmapDomain ℚ ℚ (lower x h)

/-- Total charge. It is defined on finite supports, even for infinitely many intervals. -/
def total (α : Type) : (α →₀ ℚ) →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => 1)

@[simp] theorem total_single {α : Type} (i : α) (q : ℚ) :
    total α (.single i q) = q := by simp [total]

theorem total_map {α β : Type} (f : α → β) (c : α →₀ ℚ) :
    total β (Finsupp.lmapDomain ℚ ℚ f c) = total α c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | single i q => simp

/-- All generators map with the same orientation to one component. -/
theorem descend_eq_single (hx : ∀ u, |x u - u| < η) (hab : b + 2 * η ≤ a)
    (h : b ≤ a) (i : Components x a) (c : Charges x a) :
    descend x h c = Finsupp.single (lower x h i) (total _ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add,map_add,hy,hz,Finsupp.single_add]
  | single j q =>
    simp only [descend,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,total_single]
    rw [lower_constant hx hab h j i]

theorem descend_zero (hx : ∀ u, |x u - u| < η) (hab : b + 2 * η ≤ a)
    (h : b ≤ a) {c : Charges x a} (hc : total _ c = 0) :
    descend x h c = 0 := by
  have hp : a < x (a + η) := by linarith [(abs_lt.mp (hx (a + η))).1]
  let i : Components x a := .mk ⟨a + η,hp⟩
  rw [descend_eq_single hx hab h i c,hc,Finsupp.single_zero]

theorem descend_sub_map (hx : ∀ u, |x u - u| < η) (hab : b + 2 * η ≤ a)
    (h : b ≤ a) (f : Components x a → Components x a) (c : Charges x a) :
    descend x h (c - Finsupp.lmapDomain ℚ ℚ f c) = 0 := by
  apply descend_zero hx hab
  rw [map_sub,total_map,sub_self]

/-- The positive deck translation preserves the strict upper cut. -/
def shift (period : ∀ u, x (u + 1) = x u + 1) (a : ℝ) :
    C(↥(cut x a), ↥(cut x a)) := by
  have hs (u : ℝ) (hu : u ∈ cut x a) : u + 1 ∈ cut x a := by
    change a < x u at hu
    change a < x (u + 1)
    rw [period]
    linarith
  exact ⟨fun p => ⟨p.val + 1,hs p.val p.property⟩,
    (continuous_subtypeVal.add continuous_const).subtype_mk _⟩

/-- The map on interval classes induced by the positive deck translation. -/
def pushed (period : ∀ u, x (u + 1) = x u + 1) (a : ℝ) :
    Charges x a →ₗ[ℚ] Charges x a :=
  Finsupp.lmapDomain ℚ ℚ (shift period a).continuous.connectedComponentsMap

theorem cancel (hx : ∀ u, |x u - u| < η) (period : ∀ u, x (u + 1) = x u + 1)
    (hab : b + 2 * η ≤ a) (h : b ≤ a) (c : Charges x a) :
    descend x h (c - pushed period a c) = 0 :=
  descend_sub_map hx hab h _ _

end
end WildKnot.GraphComponents
