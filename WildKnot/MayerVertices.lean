module

public import WildKnot.Deck
public import WildKnot.MayerAxes

@[expose] public section

/-!
# Vanishing of H₀ for nontrivial transport

An edge joins the two corresponding vertex generators with a Laurent
multiplier. A loop with nonzero angular winding kills its base vertex in
the quotient by boundaries. Connectivity then kills every vertex.
-/

namespace WildKnot.MV
open Chains
noncomputable section

def multiplier (r : ℕ) (a b : ℤ) : Coeff := t ^ a * s r ^ b

theorem multiplier_ne (r : ℕ) (a b : ℤ) : multiplier r a b ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ t_ne) (zpow_ne_zero _ (s_ne r))

theorem multiplier_add (r : ℕ) (a b c d : ℤ) :
    multiplier r (a+c) (b+d) = multiplier r a b * multiplier r c d := by
  simp only [multiplier,zpow_add₀ t_ne,zpow_add₀ (s_ne r)]
  ring

theorem multiplier_order (r : ℕ) (a b : ℤ) : (multiplier r a b).order = b * r := by
  rw [multiplier, HahnSeries.order_mul (zpow_ne_zero _ t_ne) (zpow_ne_zero _ (s_ne r)),
    Deck.zorder t_ne, Deck.zorder (s_ne r), s_order, t_order, mul_zero, zero_add]

theorem angular_nontrivial {r : ℕ} (hr : 0 < r) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    multiplier r a b ≠ 1 := by
  intro h
  have d := multiplier_order r a b
  rw [h, HahnSeries.order_one] at d
  exact mul_ne_zero hb (Int.natCast_ne_zero.mpr hr.ne') d.symm

/-- Zero- and one-cell incidence data, allowing a choice of endpoint frames. -/
structure Graph (r : ℕ) (A : Chain) where
  V : Type
  E : Type
  vertex : V → A.C₀
  spans : Submodule.span Coeff (Set.range vertex) = ⊤
  edge : E → A.C₁
  src : E → V
  dst : E → V
  meridian : E → ℤ
  angle : E → ℤ
  boundary : ∀ e, A.d₁ (edge e) =
    multiplier r (meridian e) (angle e) • vertex (dst e) - vertex (src e)

namespace Graph

variable {r : ℕ} {A : Chain} (P : Graph r A)

/-- A walk with the two total exponents. Edges can be traversed in either direction. -/
inductive Walk : P.V → P.V → ℤ → ℤ → Prop
  | edge (e : P.E) : Walk (P.src e) (P.dst e) (P.meridian e) (P.angle e)
  | refl (x : P.V) : Walk x x 0 0
  | symm {x y a b} : Walk x y a b → Walk y x (-a) (-b)
  | trans {x y z a b c d} : Walk x y a b → Walk y z c d → Walk x z (a+c) (b+d)

def Connected : Prop := ∀ x y, ∃ a b, P.Walk x y a b

def H₀class (x : P.V) : A.C₀ ⧸ LinearMap.range A.d₁ :=
  (LinearMap.range A.d₁).mkQ (P.vertex x)

variable {P}

theorem Walk.transport {x y a b} (w : P.Walk x y a b) :
    P.H₀class x = multiplier r a b • P.H₀class y := by
  induction w with
  | edge e =>
    have h : (LinearMap.range A.d₁).mkQ (A.d₁ (P.edge e)) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨P.edge e,rfl⟩
    rw [P.boundary,map_sub,map_smul] at h
    exact (eq_of_sub_eq_zero h).symm
  | refl x => simp [multiplier]
  | symm h ih =>
    rw [ih,smul_smul,← multiplier_add,neg_add_cancel,neg_add_cancel]
    simp [multiplier]
  | trans h g ih ig => rw [ih,ig,smul_smul,multiplier_add]

theorem loop_zero {x : P.V} {a b} (loop : P.Walk x x a b)
    (ht : multiplier r a b ≠ 1) : P.H₀class x = 0 := by
  apply (smul_eq_zero_iff_right (sub_ne_zero.mpr ht)).mp
  rw [sub_smul,one_smul,← loop.transport,sub_self]

theorem onto_of_loop (hc : P.Connected) {x : P.V} {a b} (loop : P.Walk x x a b)
    (ht : multiplier r a b ≠ 1) : Function.Surjective A.d₁ := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← P.spans, Submodule.span_le]
  rintro _ ⟨y,rfl⟩
  obtain ⟨m,n,w⟩ := hc y x
  apply (Submodule.Quotient.mk_eq_zero _).mp
  change P.H₀class y = 0
  rw [w.transport,loop_zero loop ht,smul_zero]

theorem onto_of_angle (hr : 0 < r) (hc : P.Connected) {x : P.V} {a b}
    (loop : P.Walk x x a b) (hb : b ≠ 0) : Function.Surjective A.d₁ :=
  onto_of_loop hc loop (angular_nontrivial hr a hb)

end Graph

/-- The vertex basis of a finite vertex set in a completed complex. -/
def vertexBasis {D : Cells} (U : D.Part) (hU : U.S₀.Finite) :
    Module.Basis U.S₀ Coeff U.complex.C₀ := by
  let : Fintype U.S₀ := hU.fintype
  exact (Pi.basisFun Coeff U.S₀).map (finiteEquiv D.w₀ U.S₀ hU).symm

/-- Construct the axis-comparison segment from two subcomplexes and a connected
boundary carrying a walk of nonzero angular winding. -/
def AxisCut.ofGraph {D : Cells} (U V : D.Part) {cost n r : ℕ}
    (hfin : U.S₁.Finite) (hbound : U.S₁.ncard ≤ cost)
    (hr : 0 < r) (P : Graph r (U.inter V).complex) (hc : P.Connected)
    {x : P.V} {a b} (loop : P.Walk x x a b) (hb : b ≠ 0)
    (total : (U.union V).H₁ ≃ₗ[Coeff] Vec n) : AxisCut cost n :=
  AxisCut.ofParts U V hfin hbound (Graph.onto_of_angle hr hc loop hb) total

end
end WildKnot.MV
