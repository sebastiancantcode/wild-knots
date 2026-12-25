module

public import WildKnot.FoxCyclic
public import WildKnot.Mayer

@[expose] public section

/-!
# Passage to the action groupoid

Given a group G acting on the sheets on the right and a scalar character, the
bar complex uses *all* arrows (j,g). Its boundaries in degree one impose the
twisted concatenation law for every composable pair. If G has the indicated
Wirtinger presentation with the specified sheet and character data, its bar
homology in degree one is isomorphic to the finite matrix calculation.

This is the algebraic comparison. It does not assume the bar complex to be
a geometric chain model of a link exterior.
-/

namespace WildKnot.Fox
open Pattern Cover Letter
noncomputable section

/-- Monodromy and a one-dimensional coefficient system on the base group. -/
structure System (G : Type) [Group G] (r : ℕ) where
  act : Fin r → G → Fin r
  act_id : ∀ j, act j 1 = j
  act_mul : ∀ j g h, act j (g*h) = act (act j g) h
  χ : G →* Coeff

namespace System

variable {G : Type} [Group G] {r : ℕ} (D : System G r)

abbrev Paths (G : Type) (r : ℕ) := (Fin r × G) →₀ Coeff
abbrev Faces (G : Type) (r : ℕ) := (Fin r × G × G) →₀ Coeff

def path (j : Fin r) (g : G) : Paths G r := Finsupp.single (j,g) 1

def d₁ : Paths G r →ₗ[Coeff] Vec r :=
  Finsupp.linearCombination Coeff fun p => D.χ p.2 • vertex (D.act p.1 p.2) - vertex p.1

@[simp] theorem d₁_path (j : Fin r) (g : G) :
    D.d₁ (path j g) = D.χ g • vertex (D.act j g) - vertex j := by
  simp [d₁,path]

def triangle (j : Fin r) (g h : G) : Paths G r :=
  path j (g*h) - (path j g + D.χ g • path (D.act j g) h)

def d₂ : Faces G r →ₗ[Coeff] Paths G r :=
  Finsupp.linearCombination Coeff fun p => D.triangle p.1 p.2.1 p.2.2

theorem sq (x : Faces G r) : D.d₁ (D.d₂ x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx,hy]
  | single p a =>
    simp only [d₂, Finsupp.linearCombination_single, triangle, map_smul, map_sub,
      map_add, d₁_path, map_mul, D.act_mul, mul_smul, smul_add, smul_sub]
    abel

/-- The three relevant terms in the bar resolution with local coefficients. -/
abbrev bar : MV.Chain where
  C₂ := Faces G r
  C₁ := Paths G r
  C₀ := Vec r
  d₂ := D.d₂
  d₁ := D.d₁
  sq := D.sq

abbrev Q := (LinearMap.range D.d₂).mkQ

theorem concat (j : Fin r) (g h : G) :
    D.Q (path j (g*h)) = D.Q (path j g) + D.χ g • D.Q (path (D.act j g) h) := by
  rw [← map_smul,← map_add]
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨Finsupp.single (j,g,h) 1,by simp [d₂,triangle]⟩

@[simp] theorem trivial_path (j : Fin r) : D.Q (path j 1) = 0 := by
  have h := D.concat j 1 1
  simpa [D.act_id] using h.symm

end System

open WildKnot.Fox.System

variable {G : Type} [Group G] {r : ℕ} {σ : Equiv.Perm (Fin r)} {T S : Coeff} {D : System G r}

/-- Complete presentation data. All group elements have a representative. The
relations are exactly the consequences of free cancellation and the nine
signed crossing equations. -/
structure Presents (D : System G r) (σ : Equiv.Perm (Fin r)) (T S : Coeff) where
  value : Word → G
  onto : Function.Surjective value
  identity : value [] = 1
  concat : ∀ u v, value (u ++ v) = value u * value v
  equality : ∀ u v, value u = value v ↔ Same u v
  action : ∀ j u, D.act j (value u) = sheet σ j u
  monodromy : ∀ u, D.χ (value u) = character T S u

namespace Presents

variable (P : Presents D σ T S)

/-- Include each positive meridian as a bar generator. -/
def expand : Edges r →ₗ[Coeff] Paths G r :=
  ∑ e : Edge r, (LinearMap.proj e : Edges r →ₗ[Coeff] Coeff).smulRight
    (path e.1 (P.value [pos e.2]))

@[simp] theorem expand_edge (j : Fin r) (a : Arc) :
    P.expand (edge j a) = path j (P.value [pos a]) := by
  simp [expand,edge,LinearMap.sum_apply,Pi.single_apply]

theorem expand_boundary (x : Edges r) :
    D.d₁ (P.expand x) = boundary σ T S x := by
  have e : D.d₁.comp P.expand = boundary σ T S := by
    apply (Pi.basisFun Coeff (Edge r)).ext
    rintro ⟨j,a⟩
    rw [Pi.basisFun_apply]
    change D.d₁ (P.expand (edge j a)) = boundary σ T S (edge j a)
    rw [expand_edge,d₁_path,P.action,P.monodromy,boundary_edge]
    by_cases h : a.val < 6 <;> simp [ends,character,multiplier,sheet,step,h,sub_smul]
  exact DFunLike.congr_fun e x

theorem expand_segment (j : Fin r) (l : Letter) :
    D.Q (P.expand (segment σ T S j l)) = D.Q (path j (P.value [l])) := by
  cases l with
  | pos a => simp [segment]
  | neg a =>
    have e : P.value [neg a] * P.value [pos a] = 1 := by
      rw [← P.concat,← P.identity]
      exact (P.equality _ _).mpr (.cancel (neg a))
    have h := D.concat j (P.value [neg a]) (P.value [pos a])
    rw [e, D.trivial_path,P.action,P.monodromy] at h
    simpa [segment,character,sheet] using (eq_neg_of_add_eq_zero_left h.symm).symm

theorem expand_chain (j : Fin r) (u : Word) :
    D.Q (P.expand (chain σ T S j u)) = D.Q (path j (P.value u)) := by
  induction u generalizing j with
  | nil => rw [chain, map_zero, map_zero, P.identity, D.trivial_path]
  | cons l u ih =>
    rw [chain, map_add, map_smul, map_add, map_smul, P.expand_segment, ih,
      show P.value (l :: u) = P.value [l] * P.value u from P.concat [l] u,
      D.concat, P.action, P.monodromy]
    simp [sheet,character]

theorem expand_onto (x : Paths G r) : ∃ y, D.Q (P.expand y) = D.Q x := by
  induction x using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨z,hz⟩ := hx
    obtain ⟨w,hw⟩ := hy
    exact ⟨z+w, by rw [map_add,map_add,hz,hw,map_add]⟩
  | single p c =>
    obtain ⟨j,g⟩ := p
    obtain ⟨u,rfl⟩ := P.onto g
    refine ⟨c • chain σ T S j u,?_⟩
    rw [map_smul, map_smul, P.expand_chain, ← map_smul, path, Finsupp.smul_single_one]

theorem expand_kills (x : Edges r) (hx : x ∈ nullChains σ T S) :
    P.expand x ∈ LinearMap.range D.d₂ := by
  have h : nullChains σ T S ≤ (LinearMap.range D.d₂).comap P.expand := by
    rw [nullChains,Submodule.span_le]
    rintro _ ⟨j,u,hu,rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, ← Submodule.Quotient.mk_eq_zero]
    change D.Q _ = _
    rw [P.expand_chain, (P.equality _ _).mpr hu, P.identity,D.trivial_path]
  exact h hx

include P in
theorem nonzero : T ≠ 0 ∧ S ≠ 0 := by
  have ne (u : Word) : character T S u ≠ 0 := by
    rw [← P.monodromy]
    intro h
    have e : D.χ (P.value u * (P.value u)⁻¹) = 1 := by rw [mul_inv_cancel,map_one]
    rw [map_mul,h,zero_mul] at e
    exact zero_ne_one e
  exact ⟨by simpa [character,multiplier] using ne [pos 0],
    by simpa [character,multiplier] using ne [pos 6]⟩

abbrev edgeQuot (σ : Equiv.Perm (Fin r)) (T S : Coeff) := (nullChains σ T S).mkQ

/-- Choose a word for each group element. Reduction modulo null chains
makes the resulting linear map independent of the choices. -/
def reduce : Paths G r →ₗ[Coeff] (Edges r ⧸ nullChains σ T S) :=
  Finsupp.linearCombination Coeff fun p =>
    edgeQuot σ T S (chain σ T S p.1 (P.onto p.2).choose)

theorem reduce_path (j : Fin r) (u : Word) :
    P.reduce (path j (P.value u)) = edgeQuot σ T S (chain σ T S j u) := by
  rw [reduce,path,Finsupp.linearCombination_single,one_smul]
  apply (Submodule.Quotient.eq _).mpr
  obtain ⟨hT,hS⟩ := P.nonzero
  rw [nullChains_eq σ T S hT hS]
  exact (respects σ T S hT hS ((P.equality _ _).mp (P.onto (P.value u)).choose_spec) j).2.2

theorem reduce_expand (x : Edges r) :
    P.reduce (P.expand x) = edgeQuot σ T S x := by
  have e : P.reduce.comp P.expand = edgeQuot σ T S := by
    apply (Pi.basisFun Coeff (Edge r)).ext
    rintro ⟨j,a⟩
    rw [Pi.basisFun_apply]
    change P.reduce (P.expand (edge j a)) = edgeQuot σ T S (edge j a)
    rw [P.expand_edge,P.reduce_path]
    simp [chain,segment]
  exact DFunLike.congr_fun e x

theorem reduce_kills : LinearMap.range D.d₂ ≤ LinearMap.ker P.reduce := by
  rw [d₂,Finsupp.range_linearCombination,Submodule.span_le]
  rintro _ ⟨⟨j,g,h⟩,rfl⟩
  obtain ⟨u,rfl⟩ := P.onto g
  obtain ⟨v,rfl⟩ := P.onto h
  change P.reduce (D.triangle j (P.value u) (P.value v)) = 0
  rw [triangle, map_sub, map_add, map_smul,
    ← P.concat, P.action, P.monodromy, P.reduce_path, P.reduce_path, P.reduce_path,
    chain_append, map_add, map_smul, sub_self]

/-- The map on first homology defined by positive meridians. -/
def onCycles : Cover.cycles σ T S →ₗ[Coeff] D.bar.cycles :=
  P.expand.restrict (fun x hx => (P.expand_boundary x).trans hx)

theorem preserves :
    (nullChains σ T S).comap (Cover.cycles σ T S).subtype ≤ D.bar.boundaries.comap P.onCycles :=
  fun x hx => P.expand_kills x.val hx

def onH₁ : Fox.H₁ σ T S →ₗ[Coeff] D.bar.H₁ :=
  ((nullChains σ T S).comap (Cover.cycles σ T S).subtype).mapQ D.bar.boundaries
    P.onCycles P.preserves

theorem oneToOne : Function.Injective P.onH₁ := by
  intro x y he
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨y,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [onH₁,Submodule.mapQ_apply, Submodule.mapQ_apply,Submodule.Quotient.eq] at he
  have h : P.expand x.val - P.expand y.val ∈ LinearMap.range D.d₂ := he
  have hz : P.reduce (P.expand x.val - P.expand y.val) = 0 := P.reduce_kills h
  rw [map_sub, P.reduce_expand, P.reduce_expand, sub_eq_zero] at hz
  exact (Submodule.Quotient.eq _).mpr ((Submodule.Quotient.eq (nullChains σ T S)).mp hz)

theorem covers : Function.Surjective P.onH₁ := by
  intro u
  obtain ⟨x,rfl⟩ := Submodule.Quotient.mk_surjective _ u
  obtain ⟨y,hy⟩ := P.expand_onto x.val
  obtain ⟨a,ha⟩ := (Submodule.Quotient.eq (LinearMap.range D.d₂)).mp hy
  have h : boundary σ T S y = 0 := by
    have hx : D.d₁ x.val = 0 := x.property
    have eq := D.sq a
    rw [ha,map_sub,hx,sub_zero,P.expand_boundary] at eq
    exact eq
  refine ⟨Submodule.Quotient.mk (⟨y,h⟩ : Cover.cycles σ T S),?_⟩
  rw [onH₁, Submodule.mapQ_apply,Submodule.Quotient.eq]
  exact ⟨a,ha⟩

def equiv : Fox.H₁ σ T S ≃ₗ[Coeff] D.bar.H₁ :=
  LinearEquiv.ofBijective P.onH₁ ⟨P.oneToOne,P.covers⟩

def matrixEquiv : D.bar.H₁ ≃ₗ[Coeff] Cover.H₁ σ T S :=
  P.equiv.symm.trans (toCover σ T S P.nonzero.1 P.nonzero.2)

end Presents
end
end WildKnot.Fox
