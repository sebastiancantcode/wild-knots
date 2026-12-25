module

public import WildKnot.FoxGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

@[expose] public section

/-!
# Twisted path chains and the fundamental group

The generators are actual continuous paths with an initial sheet. A face
consists of three paths and a homotopy from the composite of the first two
to the third, relative to both endpoints. The relations impose exactly
homotopy invariance and the twisted concatenation rule.

Paths from a fixed base point to each point trivialize the fibers. Closing
each edge up at the base point and including representatives of based loops
give inverse maps on first homology. Multiplication in the opposite of the
mathlib fundamental group reads paths in traversal order.
-/

namespace WildKnot.PathBar
open MulOpposite
open Path.Homotopic.Quotient
noncomputable section

variable {X : Type} [TopologicalSpace X] {b x y z : X}

abbrev Loops (b : X) := (FundamentalGroup X b)ᵐᵒᵖ

def rep (g : Loops b) : Path b b :=
  (mk_surjective g.unop.toPath).choose

@[simp] theorem mk_rep (g : Loops b) : mk (rep g) = g.unop.toPath :=
  (mk_surjective g.unop.toPath).choose_spec

theorem rep_mul (g h : Loops b) : ((rep g).trans (rep h)).Homotopic (rep (g * h)) := by
  apply eq.mp
  rw [mk_trans,mk_rep,mk_rep,mk_rep]
  rfl

/-- A choice of transport paths, normalized at the base point. -/
structure Routes (b : X) where
  go : (x : X) → Path b x
  base : go b = Path.refl b

def routes [PathConnectedSpace X] (b : X) : Routes b where
  go x := by
    classical
    exact if h : x = b then h.symm ▸ Path.refl b else PathConnectedSpace.somePath b x
  base := by simp

namespace Routes
variable (R : Routes b)

def close (p : Path x y) : Loops b :=
  op (FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk (R.go x)).trans (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk (R.go y)).symm))

theorem close_eq {p q : Path x y} (h : p.Homotopic q) : R.close p = R.close q := by
  unfold close
  rw [eq.mpr h]

theorem close_trans (p : Path x y) (q : Path y z) :
    R.close (p.trans q) = R.close p * R.close q := by
  unfold close
  rw [mk_trans, ← op_mul]
  rw [show ∀ (a c : Path.Homotopic.Quotient b b),
      FundamentalGroup.fromPath a * FundamentalGroup.fromPath c =
        FundamentalGroup.fromPath (c.trans a) from fun _ _ => rfl]
  apply congrArg (fun p => op (FundamentalGroup.fromPath p))
  simp only [trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk (R.go y)).symm (Path.Homotopic.Quotient.mk (R.go y)),symm_trans,refl_trans]

@[simp] theorem close_go (x : X) : R.close (R.go x) = 1 := by
  unfold close
  rw [R.base, mk_refl,refl_trans,trans_symm]
  rfl

@[simp] theorem close_rep (g : Loops b) : R.close (rep g) = g := by
  unfold close
  rw [R.base,mk_refl,refl_trans,mk_rep,show (refl b).symm = refl b by
    rw [← mk_refl,← mk_symm,Path.refl_symm],trans_refl]
  rfl

theorem spoke (p : Path x y) : ((R.go x).trans p).Homotopic
    ((rep (R.close p)).trans (R.go y)) := by
  apply eq.mp
  rw [mk_trans,mk_trans,mk_rep]
  change _ = (((Path.Homotopic.Quotient.mk (R.go x)).trans (Path.Homotopic.Quotient.mk p)).trans (Path.Homotopic.Quotient.mk (R.go y)).symm).trans (Path.Homotopic.Quotient.mk (R.go y))
  rw [trans_assoc _ (Path.Homotopic.Quotient.mk (R.go y)).symm,symm_trans,trans_refl]

end Routes

/-- A based edge in the path complex. -/
structure Arrow (X : Type) [TopologicalSpace X] where
  start : X
  finish : X
  p : Path start finish

/-- An endpoint-preserving homotopy filling a triangular boundary. -/
structure Face (X : Type) [TopologicalSpace X] where
  a : X
  b : X
  c : X
  p : Path a b
  q : Path b c
  u : Path a c
  fill : (p.trans q).Homotopy u

abbrev V (X : Type) (r : ℕ) := (Fin r × X) →₀ Coeff
abbrev E (X : Type) [TopologicalSpace X] (r : ℕ) := (Fin r × Arrow X) →₀ Coeff
abbrev T (X : Type) [TopologicalSpace X] (r : ℕ) := (Fin r × Face X) →₀ Coeff

variable {r : ℕ} (R : Routes b) (D : Fox.System (Loops b) r)

def point (j : Fin r) (x : X) : V X r := Finsupp.single (j,x) 1
def edge (j : Fin r) (p : Path x y) : E X r := Finsupp.single (j,⟨x,y,p⟩) 1

def d₁ : E X r →ₗ[Coeff] V X r := Finsupp.linearCombination Coeff fun e =>
  D.χ (R.close e.2.p) • point (D.act e.1 (R.close e.2.p)) e.2.finish - point e.1 e.2.start

@[simp] theorem d₁_edge (j : Fin r) (p : Path x y) :
    d₁ R D (edge j p) = D.χ (R.close p) • point (D.act j (R.close p)) y - point j x := by
  simp [d₁,edge]

def triangle (j : Fin r) (f : Face X) : E X r :=
  edge j f.u - (edge j f.p + D.χ (R.close f.p) • edge (D.act j (R.close f.p)) f.q)

def d₂ : T X r →ₗ[Coeff] E X r :=
  Finsupp.linearCombination Coeff fun p => triangle R D p.1 p.2

theorem close_face (f : Face X) : R.close f.u = R.close f.p * R.close f.q :=
  (R.close_eq ⟨f.fill⟩).symm.trans (R.close_trans _ _)

theorem sq (a : T X r) : d₁ R D (d₂ R D a) = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp [hx,hy]
  | single e c =>
    simp only [d₂,Finsupp.linearCombination_single,triangle,map_smul,map_sub,
      map_add,d₁_edge,close_face,map_mul,D.act_mul,mul_smul,smul_add,smul_sub]
    abel

abbrev complex : MV.Chain where
  C₂ := T X r
  C₁ := E X r
  C₀ := V X r
  d₂ := d₂ R D
  d₁ := d₁ R D
  sq := sq R D

abbrev Q := (LinearMap.range (d₂ R D)).mkQ

theorem split (j : Fin r) {p : Path x y} {q : Path y z} {u : Path x z}
    (h : (p.trans q).Homotopic u) :
    Q R D (edge j u) =
      Q R D (edge j p) + D.χ (R.close p) • Q R D (edge (D.act j (R.close p)) q) := by
  rw [← map_smul,← map_add]
  apply (Submodule.Quotient.eq _).mpr
  exact ⟨Finsupp.single (j, ⟨x,y,z,p,q,u,h.some⟩) 1,by simp [d₂,triangle]⟩

theorem concat (j : Fin r) (p : Path x y) (q : Path y z) :
    Q R D (edge j (p.trans q)) =
      Q R D (edge j p) + D.χ (R.close p) • Q R D (edge (D.act j (R.close p)) q) :=
  split R D j (.refl _)

theorem homotopic (j : Fin r) {p q : Path x y} (h : p.Homotopic q) :
    Q R D (edge j p) = Q R D (edge j q) := by
  have hp := split R D j (Path.Homotopic.refl_trans p)
  have hq := split R D j ((Path.Homotopic.refl_trans p).trans h)
  exact hp.trans hq.symm

/-- Collapse the vertex set onto the chosen fiber. -/
def down₀ : V X r →ₗ[Coeff] Vec r :=
  Finsupp.linearCombination Coeff fun p => Cover.vertex p.1

def down₁ : E X r →ₗ[Coeff] Fox.System.Paths (Loops b) r :=
  Finsupp.linearCombination Coeff fun p => Fox.System.path p.1 (R.close p.2.p)

def down₂ : T X r →ₗ[Coeff] Fox.System.Faces (Loops b) r :=
  Finsupp.linearCombination Coeff fun p =>
    Finsupp.single (p.1, R.close p.2.p, R.close p.2.q) 1

omit [TopologicalSpace X] in
@[simp] theorem down_point (j : Fin r) (x : X) : down₀ (point j x) = Cover.vertex j := by
  simp [down₀,point]

@[simp] theorem down_edge (j : Fin r) (p : Path x y) :
    down₁ R (edge j p) = Fox.System.path j (R.close p) := by
  simp [down₁,edge]

/-- Closing up paths at the base point defines a chain map. -/
def down : MV.Map (complex R D) D.bar where
  f₂ := down₂ R
  f₁ := down₁ R
  f₀ := down₀
  comm₁ c := by
    change D.d₁ (down₁ R c) = down₀ (d₁ R D c)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | single p a =>
      obtain ⟨j,x,y,p⟩ := p
      rw [← Finsupp.smul_single_one]
      change D.d₁ (down₁ R (a • edge j p)) = down₀ (d₁ R D (a • edge j p))
      simp
  comm₂ c := by
    change D.d₂ (down₂ R c) = down₁ R (d₂ R D c)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | single p a =>
      simp [down₂, Fox.System.d₂, d₂, triangle, Fox.System.triangle, close_face]

def up₀ (b : X) : Vec r →ₗ[Coeff] V X r :=
  ∑ j : Fin r, (LinearMap.proj j : Vec r →ₗ[Coeff] Coeff).smulRight (point j b)

def up₁ : Fox.System.Paths (Loops b) r →ₗ[Coeff] E X r :=
  Finsupp.linearCombination Coeff fun p => edge p.1 (rep p.2)

def up₂ : Fox.System.Faces (Loops b) r →ₗ[Coeff] T X r :=
  Finsupp.linearCombination Coeff fun p =>
    Finsupp.single (p.1,⟨b,b,b,rep p.2.1,rep p.2.2,rep (p.2.1*p.2.2),
      (rep_mul p.2.1 p.2.2).some⟩) 1

omit [TopologicalSpace X] in
@[simp] theorem up_vertex (b : X) (j : Fin r) :
    up₀ b (Cover.vertex j) = point j b := by
  simp [up₀,Cover.vertex,LinearMap.sum_apply,Pi.single_apply]

@[simp] theorem up_path (j : Fin r) (g : Loops b) :
    up₁ (Fox.System.path j g) = edge j (rep g) := by
  simp [up₁,Fox.System.path]

/-- Include representatives of loops as paths in X. -/
def up : MV.Map D.bar (complex R D) where
  f₂ := up₂
  f₁ := up₁
  f₀ := up₀ b
  comm₁ c := by
    change d₁ R D (up₁ c) = up₀ b (D.d₁ c)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | single p a =>
      obtain ⟨j,g⟩ := p
      rw [← Finsupp.smul_single_one]
      change d₁ R D (up₁ (a • Fox.System.path j g)) = up₀ b (D.d₁ (a • Fox.System.path j g))
      simp
  comm₂ c := by
    change d₂ R D (up₂ c) = up₁ (D.d₂ c)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h k => simp [h,k]
    | single p a =>
      simp [up₂, Fox.System.d₂, d₂, triangle, Fox.System.triangle]

theorem down_up (v : Fox.System.Paths (Loops b) r) : down₁ R (up₁ v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h k => simp [h,k]
  | single p a =>
    obtain ⟨j,g⟩ := p
    rw [← Finsupp.smul_single_one]
    change down₁ R (up₁ (a • Fox.System.path j g)) = a • Fox.System.path j g
    simp

/-- Cone on vertices using the chosen transport paths. -/
def cone : V X r →ₗ[Coeff] E X r :=
  Finsupp.linearCombination Coeff fun p => edge p.1 (R.go p.2)

@[simp] theorem cone_point (j : Fin r) (x : X) :
    cone R (point j x) = edge j (R.go x) := by simp [cone,point]

theorem on_edge (j : Fin r) (p : Path x y) :
    Q R D (edge j p) = Q R D (up₁ (down₁ R (edge j p))) +
      Q R D (cone R (d₁ R D (edge j p))) := by
  have h := homotopic R D j (R.spoke p)
  rw [concat,concat,Routes.close_go,Routes.close_rep,map_one,D.act_id,one_smul] at h
  rw [down_edge,up_path,d₁_edge,map_sub,map_smul,cone_point,cone_point,map_sub,map_smul]
  exact (eq_sub_of_add_eq' h).trans (by abel)

theorem up_down (v : E X r) :
    Q R D v = Q R D (up₁ (down₁ R v)) + Q R D (cone R (d₁ R D v)) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y h k =>
    simp only [map_add,h,k]
    abel
  | single p a =>
    obtain ⟨j,x,y,p⟩ := p
    rw [← Finsupp.smul_single_one]
    change Q R D (a • edge j p) = Q R D (up₁ (down₁ R (a • edge j p))) +
      Q R D (cone R (d₁ R D (a • edge j p)))
    simp only [map_smul,← smul_add]
    exact congrArg (a • ·) (on_edge R D j p)

theorem left : Function.LeftInverse (up R D).induced (down R D).induced := by
  intro v
  obtain ⟨x,hx,rfl⟩ := (complex R D).represent v
  rw [MV.Map.induced_cls,MV.Map.induced_cls]
  symm
  apply ((complex R D).cls_eq _ _).mpr
  have h := up_down R D x
  change d₁ R D x = 0 at hx
  rw [hx,map_zero,map_zero,add_zero] at h
  exact (Submodule.Quotient.eq (LinearMap.range (d₂ R D))).mp h

theorem right : Function.RightInverse (up R D).induced (down R D).induced := by
  intro v
  obtain ⟨x,hx,rfl⟩ := D.bar.represent v
  rw [MV.Map.induced_cls,MV.Map.induced_cls]
  apply (D.bar.cls_eq _ _).mpr
  refine ⟨0,?_⟩
  change D.d₂ 0 = down₁ R (up₁ x) - x
  rw [map_zero,down_up,sub_self]

/-- The twisted first homology of the continuous path complex is the
twisted bar homology of the base point group acting on the sheets. -/
def equiv : (complex R D).H₁ ≃ₗ[Coeff] D.bar.H₁ :=
  LinearEquiv.ofBijective (down R D).induced ⟨(left R D).injective,(right R D).surjective⟩

/-- Transport choices for the vertices lead to isomorphic homology groups. -/
def changeRoutes (R' : Routes b) :
    (complex R D).H₁ ≃ₗ[Coeff] (complex R' D).H₁ :=
  (equiv R D).trans (equiv R' D).symm

/-- Only the hypotheses on the fundamental group and positive generators
remain in this comparison with the lifted matrix complex. -/
def matrixEquiv {σ : Equiv.Perm (Fin r)} {t₀ s₀ : Coeff}
    (P : Fox.Presents D σ t₀ s₀) :
    (complex R D).H₁ ≃ₗ[Coeff] Cover.H₁ σ t₀ s₀ :=
  (equiv R D).trans P.matrixEquiv

end
end WildKnot.PathBar
