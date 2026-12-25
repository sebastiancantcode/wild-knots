module

public import WildKnot.RotationSingular

@[expose] public section

/-!
# Acyclicity on a topological torus

For any homeomorphism from a space to the product of two circles,
we prove that all based loop classes commute. A single loop with
nontrivial monodromy suffices to produce the singular contraction
needed when the complement is cut into blocks.
-/

namespace WildKnot.Surface
noncomputable section

open Standard

variable {X : Type} [TopologicalSpace X] {b : X}

def first (e : X ≃ₜ Angle × Angle) : C(X, Angle) :=
  ContinuousMap.fst.comp e.toContinuousMap

def second (e : X ≃ₜ Angle × Angle) : C(X, Angle) :=
  ContinuousMap.snd.comp e.toContinuousMap

def recover (e : X ≃ₜ Angle × Angle) (p : Path b b) : Path b b :=
  ((((p.map (first e).continuous).prod (p.map (second e).continuous)).map
    e.symm.continuous).cast (e.symm_apply_apply b).symm (e.symm_apply_apply b).symm)

theorem recover_eq (e : X ≃ₜ Angle × Angle) (p : Path b b) : recover e p = p :=
  Path.ext (funext fun t => e.symm_apply_apply (p t))

theorem ext (e : X ≃ₜ Angle × Angle) {g h : Loops b}
    (ha : winding (first e) g = winding (first e) h)
    (hb : winding (second e) g = winding (second e) h) : g = h := by
  obtain ⟨p,rfl⟩ := loopClass_onto g
  obtain ⟨q,rfl⟩ := loopClass_onto h
  obtain ⟨A⟩ := winding_homotopic (first e) p q ha
  obtain ⟨B⟩ := winding_homotopic (second e) p q hb
  have H : (recover e p).Homotopy (recover e q) :=
    ((Path.Homotopic.prodHomotopy A B).map e.symm.toContinuousMap).pathCast
      (e.symm_apply_apply b).symm (e.symm_apply_apply b).symm
  have hpq : p.Homotopic q := ⟨H.cast (recover_eq _ _) (recover_eq _ _)⟩
  exact congrArg (fun s => MulOpposite.op (FundamentalGroup.fromPath s))
    (Path.Homotopic.Quotient.eq.mpr hpq)

theorem comm (e : X ≃ₜ Angle × Angle) (g h : Loops b) : g*h = h*g := by
  apply ext e <;> rw [winding_mul,winding_mul,add_comm]

/-- A concrete torus with its coefficient data. -/
structure System (X : Type) [TopologicalSpace X] where
  chart : X ≃ₜ Angle × Angle
  base : X
  routes : PathBar.Routes base
  transport : Fox.System (Loops base) 1
  loop : Loops base
  nontrivial : transport.χ loop ≠ 1

namespace System

variable (T : System X)

abbrev singular := PathBar.Singular.complex T.routes T.transport

def contracted : Fox.System.Contracted T.singular :=
  PathBar.singularContract T.routes T.transport
    (T.transport.contract T.loop (fun g => comm T.chart g T.loop)
      (fun _ => Subsingleton.elim _ _) T.nontrivial)

theorem vanish : Subsingleton T.singular.H₁ := T.contracted.acyclic

theorem onto : Function.Surjective T.singular.d₁ := T.contracted.onto

def model (r : ℕ) : MV.TorusModel r T.singular := T.contracted.torusModel _

/-- A chain comparison with a cut surface only needs one homotopy
through degree one. The decomposition then follows from exactness. -/
def transfer {A : MV.Chain} {F : MV.Map A T.singular} {G : MV.Map T.singular A}
    (H : MV.Retracts F G) (r : ℕ) : MV.TorusModel r A :=
  (A.contract (H.onto T.onto)
    (A.vanishing.mpr (H.exact T.contracted.exact))).torusModel r

end System
end
end WildKnot.Surface
