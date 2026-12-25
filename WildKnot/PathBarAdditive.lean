module

public import WildKnot.PathBarWinding
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Subpath

@[expose] public section

/-!
# Integral transport on paths

An additive path weight depends only on homotopy relative to the endpoints.
Vanishing on loops is enough to give a potential, separately on each path
component. In preparation for filling a tube we normalize by this potential,
obtaining a weight which vanishes on every path of the overlap.
-/

namespace WildKnot.PathBar
open Topology Set unitInterval
noncomputable section

structure Weight (X : Type) [TopologicalSpace X] where
  val : {x y : X} → Path x y → ℤ
  congr : ∀ {x y : X} {p q : Path x y}, p.Homotopic q → val p = val q
  trans : ∀ {x y z : X} (p : Path x y) (q : Path y z), val (p.trans q) = val p + val q

namespace Weight
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x y z : X} (W : Weight X)

def pull (f : C(Y,X)) : Weight Y where
  val p := W.val (p.map f.continuous)
  congr h := W.congr (h.map f)
  trans p q := by rw [Path.map_trans,W.trans]

def add (V : Weight X) : Weight X where
  val p := W.val p + V.val p
  congr h := by rw [W.congr h,V.congr h]
  trans p q := by rw [W.trans,V.trans]; abel

def scale (n : ℤ) : Weight X where
  val p := n * W.val p
  congr h := by rw [W.congr h]
  trans p q := by rw [W.trans,mul_add]

def gauge (v : X → ℤ) : Weight X where
  val {x y} p := v x + W.val p - v y
  congr h := by rw [W.congr h]
  trans p q := by rw [W.trans]; abel

def ofHom {b : Y} (f : C(X,Y)) (R : Routes b)
    (χ : Loops b →* Multiplicative ℤ) : Weight X where
  val p := (χ (R.close (p.map f.continuous))).toAdd
  congr h := by rw [R.close_eq (h.map f)]
  trans p q := by rw [Path.map_trans,R.close_trans,map_mul]; rfl

def angle (f : C(X,Angle)) : Weight X where
  val p := Standard.winding (ContinuousMap.id Angle)
    ((routes 0).close (p.map f.continuous))
  congr h := by rw [Routes.close_eq _ (h.map f)]
  trans p q := by rw [Path.map_trans,Routes.close_trans,Standard.winding_mul]

@[simp] theorem angle_loop (f : C(X,Angle)) (p : Path x x) :
    (angle f).val p = Standard.winding f (Standard.loopClass p) := by
  unfold angle
  exact winding_close _ _ _

@[simp] theorem pull_val (f : C(Y,X)) {u v : Y} (p : Path u v) :
    (W.pull f).val p = W.val (p.map f.continuous) := rfl

@[simp] theorem gauge_loop (v : X → ℤ) (p : Path x x) :
    (W.gauge v).val p = W.val p := by
  change v x + W.val p - v x = W.val p
  abel

@[simp] theorem refl_val (x : X) : W.val (Path.refl x) = 0 := by
  have h := W.congr (Path.Homotopic.refl_trans (Path.refl x))
  rw [W.trans] at h
  omega

@[simp] theorem symm_val (p : Path x y) : W.val p.symm = -W.val p := by
  have h := W.congr (Path.Homotopic.symm_trans p)
  rw [W.trans,W.refl_val] at h
  omega

@[simp] theorem cast_val (p : Path x y) {u v : X} (e : u = x) (d : v = y) :
    W.val (p.cast e d) = W.val p := by subst u v; rfl

theorem homotopy {f g : C(Y,X)} (H : f.Homotopy g) {u : Y} (p : Path u u) :
    W.val (p.map f.continuous) = W.val (p.map g.continuous) := by
  have h := W.congr (Path.Homotopic.map_trans_evalAt H p)
  rw [W.trans,W.trans] at h
  omega

/-- Zero holonomy on every component. -/
def Vanishes : Prop := ∀ (x : X) (p : Path x x), W.val p = 0

def potential (x : X) := W.val (Total.spoke x)

theorem potential_eq (h : W.Vanishes) (p : Path x y) :
    W.potential x + W.val p = W.potential y := by
  have aux {u v : X} (e : u = v) (a : Path u x) (b : Path v y) :
      W.val a + W.val p = W.val b := by
    subst v
    have hz := h u ((a.trans p).trans b.symm)
    rw [W.trans,W.trans,W.symm_val] at hz
    omega
  exact aux (Total.root_eq p) (Total.spoke x) (Total.spoke y)

def edge (p : C(I,X)) : ℤ := W.val (⟨p,rfl,rfl⟩ : Path (p 0) (p 1))

@[simp] theorem edge_path (p : Path x y) : W.edge p.toContinuousMap = W.val p :=
  W.cast_val p p.source p.target

theorem edge_square (F : C(I × I,X)) :
    W.edge ⟨fun t => F (0,t),by fun_prop⟩ + W.edge ⟨fun t => F (t,1),by fun_prop⟩ =
      W.edge ⟨fun t => F (t,0),by fun_prop⟩ + W.edge ⟨fun t => F (1,t),by fun_prop⟩ := by
  let H : ContinuousMap.Homotopy (⟨fun t => F (0,t),by fun_prop⟩ : C(I,X))
      ⟨fun t => F (1,t),by fun_prop⟩ := ⟨F,fun _ => rfl,fun _ => rfl⟩
  have h := W.congr (Path.Homotopic.map_trans_evalAt H Path.id)
  rw [W.trans,W.trans] at h
  exact h

variable (U V : Set X)

def overlap : C(↥(U ∩ V),↥U) := ContinuousMap.inclusion inter_subset_left

def extension (A : Weight U) (x : U) : ℤ := by
  classical
  exact if h : x.val ∈ V then (A.pull (overlap U V)).potential ⟨x.val,x.property,h⟩ else 0

def normalize (A : Weight U) := A.gauge (extension U V A)

theorem normalize_zero (A : Weight U) (h : (A.pull (overlap U V)).Vanishes)
    {u v : ↥(U ∩ V)} (p : Path u v) :
    (normalize U V A).val (p.map (overlap U V).continuous) = 0 := by
  change extension U V A (overlap U V u) + (A.pull (overlap U V)).val p -
    extension U V A (overlap U V v) = 0
  rw [extension,extension,dite_eq_left (show (overlap U V u).val ∈ V from u.property.2),
    dite_eq_left (show (overlap U V v).val ∈ V from v.property.2)]
  exact sub_eq_zero.mpr (potential_eq _ h p)

end Weight
end
end WildKnot.PathBar
