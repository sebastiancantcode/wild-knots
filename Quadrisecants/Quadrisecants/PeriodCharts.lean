import Quadrisecants.PeriodChartsGlue
import Quadrisecants.Source
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Source charts from two pullbacks of a lift

Trivialize the two coefficient systems and the given target torsor
in small source charts. These data precede the choice of a lift. Choose
one point over each chart origin and extend by transport. Comparing
their coordinates gives locally constant translations satisfying the
lift and cocycle equations.
-/

namespace Quadrisecants.AffinePeriod
open CategoryTheory Set Trace
open scoped Topology
noncomputable section

universe z

variable {X Y Z G ι E M : Type*} [TopologicalSpace X] [Groupoid Z]
  [AddCommGroup E] [Module ℚ E] [AddCommGroup M] [Module ℚ M]
  {q : E →ₗ[ℚ] M} {D : Transport Z M}

/-- A local frame for the pullbacks of the original data. On chart a,
leg gives paths in the lifted groupoid from a fixed point to the sheet.
L and N change the E and M coordinates to the parallel trivialization.
The chart origin of the given torsor starts at m and moves by D. -/
structure Charts (δ : G → Deck q D) (f : X → Y) (U : ι → Set Y)
    (g : ι → ι → Y → (E →ₗ[ℚ] E)) (d : ι → ι → Y → M) where
  B : Sheets δ X
  κ : Type z
  τ : κ → ι
  V : κ → Set X
  opens : ∀ a, IsOpen (V a)
  sub : ∀ a x, x ∈ V a → f x ∈ U (τ a)
  cover : ∀ i x, f x ∈ U i → ∃ a, τ a = i ∧ x ∈ V a
  s : κ → Bool
  side : ∀ a, V a ⊆ B.side (s a)
  center : κ → Z
  leg : ∀ a x, x ∈ V a → (center a ⟶ B.point (s a) x)
  along : ∀ a {x y : X} (p : Path x y) (hx : x ∈ V a) (hy : y ∈ V a)
      (hp : ∀ t, p t ∈ V a),
    leg a x hx ≫ B.move (s a) p (fun t => side a (hp t)) = leg a y hy
  L : κ → E ≃ₗ[ℚ] E
  N : κ → M ≃ₗ[ℚ] M
  compat : ∀ a v, q (L a v) = N a (q v)
  linear : ∀ a b x, x ∈ V a → x ∈ V b → ∀ v,
    B.linear (s a) (s b) x (L b v) = L a (g (τ a) (τ b) (f x) v)
  m : κ → M
  origin : ∀ a b x (ha : x ∈ V a) (hb : x ∈ V b),
    B.target (s a) (s b) x (m b + D.shift (leg b x hb)) =
      m a + D.shift (leg a x ha) + N a (d (τ a) (τ b) (f x))

namespace Charts
variable {δ : G → Deck q D} {f : X → Y} {U : ι → Set Y}
  {g : ι → ι → Y → (E →ₗ[ℚ] E)} {d : ι → ι → Y → M}
  (F : Charts δ f U g d) (hq : Function.Surjective q)
  {A : Lift q D} (C : ∀ a, (δ a).Comparison A)

/-- The same starting point is used over the entire chart. -/
def lifted (A : Lift q D) (a : F.κ) (x : X) (h : x ∈ F.V a) : E :=
  Classical.choose (hq (F.m a - A.offset (F.center a))) + A.T.shift (F.leg a x h)

theorem lifted_project (A : Lift q D) (a : F.κ) (x : X) (h : x ∈ F.V a) :
    A.project (F.B.point (F.s a) x) (F.lifted hq A a x h) =
      F.m a + D.shift (F.leg a x h) := by
  rw [lifted, A.natural, Lift.project, Classical.choose_spec (hq _), sub_add_cancel]

theorem lifted_along (A : Lift q D) (a : F.κ) {x y : X} (p : Path x y)
    (hx : x ∈ F.V a) (hy : y ∈ F.V a) (hp : ∀ t, p t ∈ F.V a) :
    F.lifted hq A a y hy = F.lifted hq A a x hx +
      A.T.shift (F.B.move (F.s a) p (fun t => F.side a (hp t))) := by
  rw [lifted, lifted, add_assoc, ← A.T.comp, F.along a p hx hy hp]

open Classical in
def disp (a b : F.κ) (x : X) : E :=
  if h : x ∈ F.V a ∩ F.V b then
    (F.L a).symm (F.B.change C (F.s a) (F.s b) x (F.lifted hq A b x h.2) -
      F.lifted hq A a x h.1)
  else 0

theorem disp_spec (a b : F.κ) (x : X) (ha : x ∈ F.V a) (hb : x ∈ F.V b) :
    F.B.change C (F.s a) (F.s b) x (F.lifted hq A b x hb) =
      F.lifted hq A a x ha + F.L a (F.disp hq C a b x) := by
  rw [disp, dite_eq_left (show x ∈ F.V a ∩ F.V b from ⟨ha, hb⟩),
    LinearEquiv.apply_symm_apply, add_sub_cancel]

theorem projects (a b : F.κ) (x : X) (ha : x ∈ F.V a) (hb : x ∈ F.V b) :
    q (F.disp hq C a b x) = d (F.τ a) (F.τ b) (f x) := by
  have eq := F.B.change_project C (F.s a) (F.s b) (F.side a ha) (F.side b hb)
    (F.lifted hq A b x hb)
  rw [F.disp_spec hq C a b x ha hb, F.lifted_project, F.origin a b x ha hb] at eq
  have shift (v w : E) : A.project (F.B.point (F.s a) x) (v + w) =
      A.project (F.B.point (F.s a) x) v + q w := by
    rw [Lift.project, Lift.project, map_add, add_right_comm]
  rw [shift, F.lifted_project, F.compat] at eq
  exact (F.N a).injective (add_left_cancel eq)

theorem cocycle (a b c : F.κ) (x : X)
    (ha : x ∈ F.V a) (hb : x ∈ F.V b) (hc : x ∈ F.V c) :
    F.disp hq C a c x =
      F.disp hq C a b x + g (F.τ a) (F.τ b) (f x) (F.disp hq C b c x) := by
  have eq := F.B.change_comp C (F.s a) (F.s b) (F.s c) x (F.lifted hq A c x hc)
  rw [F.disp_spec hq C b c x hb hc, F.B.change_add, F.disp_spec hq C a b x ha hb,
    F.linear a b x ha hb, F.disp_spec hq C a c x ha hc, add_assoc, ← map_add] at eq
  exact (F.L a).injective (add_left_cancel eq.symm)

theorem disp_along (a b : F.κ) {x y : X} (p : Path x y)
    (hx : x ∈ F.V a ∩ F.V b) (hy : y ∈ F.V a ∩ F.V b) (hp : ∀ t, p t ∈ F.V a ∩ F.V b) :
    F.disp hq C a b y = F.disp hq C a b x := by
  have pa := fun t => (hp t).1
  have pb := fun t => (hp t).2
  have eq := F.disp_spec hq C a b y hy.1 hy.2
  rw [F.lifted_along hq A b p hx.2 hy.2 pb, F.lifted_along hq A a p hx.1 hy.1 pa,
    F.B.change_natural C (F.s a) (F.s b) p (fun t => F.side a (pa t)) (fun t => F.side b (pb t)),
    F.disp_spec hq C a b x hx.1 hx.2, add_right_comm] at eq
  exact (F.L a).injective (add_left_cancel eq.symm)

variable [LocallyPathConnectedSpace X]

theorem parallel (a b : F.κ) : Parallel (F.V a ∩ F.V b) (F.disp hq C a b) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have h := pathComponentIn_mem_nhds (((F.opens a).inter (F.opens b)).mem_nhds x.property)
  filter_upwards [(continuous_subtype_val.tendsto x).eventually h] with y hy
  obtain ⟨p,hp⟩ := hy
  exact F.disp_along hq C a b p x.property y.property hp

/-- Glue the two pullbacks into the source data needed for transfer. -/
def source : Source f U g q d where
  κ := F.κ
  τ := F.τ
  V := F.V
  b := F.disp hq C
  opens := F.opens
  sub := F.sub
  cover := F.cover
  lifts := ⟨F.parallel hq C, F.projects hq C, F.cocycle hq C⟩

end Charts
end
end Quadrisecants.AffinePeriod
