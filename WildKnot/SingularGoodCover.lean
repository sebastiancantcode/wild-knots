module

public import WildKnot.SingularHeight
public import WildKnot.SingularColumn
public import WildKnot.BoundedTorusCover
public import WildKnot.EnergyBoundaries

@[expose] public section

/-!
# Bounded cone operators on chartwise singular chains

A small subcomplex consists of the simplices contained in one chart. Each
edge is coned to the center of that chart. Each vertex in a pairwise overlap
is joined to a single root in the overlap. All columns have only one term,
of coefficient 1 or −1. The filtration estimates come from the oscillation
of the chosen phase lift within a chart.
-/

namespace WildKnot.Energy
noncomputable section
open Set PathBar PathBar.Total Chains

variable {X : Type} [TopologicalSpace X] {p : C(X,Target)} (r : ℕ)

abbrev onArrows (p : C(X,Target)) (r : ℕ) : space (wt₁ p r) →ₗ[Coeff] space (wt₀ p r) :=
  (cells p r).d₁.linear

abbrev onFaces (p : C(X,Target)) (r : ℕ) : space (wt₂ p r) →ₗ[Coeff] space (wt₁ p r) :=
  (cells p r).d₂.linear

theorem vertex_atom (p : C(X,Target)) {x y : X} (e : Path x y) :
    onArrows p r (atom (wt₁ p r) (⟨x,y,e⟩ : Arrow X)) =
      transport p angleRoutes (character r) e • atom (wt₀ p r) y - atom (wt₀ p r) x := by
  have h := extendOperator_pack (wt₁ p r) (wt₀ p r) (vertexBd p angleRoutes (character r))
    (fun a x h => (endpoints p r a x h).2) (arrow e)
  rw [vertexBd_arrow,map_sub,map_smul,arrow,vertex,vertex,pack_single,pack_single,pack_single] at h
  exact h

theorem triangle_atom {U : Set X} (p : C(X,Target)) (A : Chart U) (a : inside U) :
    onFaces p r (atom (wt₂ p r) (A.cone a)) =
      transport p angleRoutes (character r) a.val.p •
        atom (wt₁ p r) (A.fromPoint ⟨a.val.finish,finish_mem a.property⟩) -
      atom (wt₁ p r) (A.fromPoint ⟨a.val.start,start_mem a.property⟩) +
      atom (wt₁ p r) a.val := by
  have h := extendOperator_pack (wt₂ p r) (wt₁ p r) (faceBd p angleRoutes (character r))
    (fun f e h => (faces p r f e h).2) (simplex (A.cone a))
  rw [A.cone_boundary,map_add,map_sub,map_smul,simplex,
    pack_single,pack_single,pack_single,pack_single] at h
  exact h

namespace GoodCover
variable (A : GoodCover p)

def narrow (A : GoodCover p) (r : ℕ) : (cells p r).Part where
  S₂ := {f : C(Δ,X) | ∃ i, range f ⊆ A.U i}
  S₁ := {a : Arrow X | ∃ i, range a.p ⊆ A.U i}
  S₀ := Set.univ
  face₂ f hf e h := by
    obtain ⟨i,hi⟩ := hf
    exact ⟨i,(faces p r f e h).1.trans hi⟩
  face₁ _ _ _ _ := trivial

def chart (i : A.J) : Chart (A.U i) :=
  @Chart.ofSimplyConnected X _ (A.U i) (A.simple i)

abbrev Pair := {ij : A.J × A.J // (A.U ij.1 ∩ A.U ij.2).Nonempty}

def root (ij : A.Pair) : X := ij.property.choose

def pairOf {i j : A.J} (x : ↥(A.U i ∩ A.U j)) : A.Pair :=
  ⟨(i,j),x.val,x.property⟩

theorem joined {i j : A.J} (x : ↥(A.U i ∩ A.U j)) :
    JoinedIn (A.U i ∩ A.U j) x.val (A.root (A.pairOf x)) := by
  rcases A.overlap i j with h|h
  · exact ((A.pairOf x).property.ne_empty h).elim
  exact h.joinedIn _ x.property _ (A.pairOf x).property.choose_spec

def toRoot {i j : A.J} (x : ↥(A.U i ∩ A.U j)) : Arrow X :=
  ⟨x.val,A.root (A.pairOf x),(A.joined x).somePath⟩

theorem toRoot_inside {i j : A.J} (x : ↥(A.U i ∩ A.U j)) :
    range (A.toRoot x).p ⊆ A.U i ∩ A.U j := by
  rintro _ ⟨t,rfl⟩
  exact (A.joined x).somePath_mem t

def loss (A : GoodCover p) (r : ℕ) := -(A.bound.choose * r)

theorem nonpos : A.loss r ≤ 0 :=
  neg_nonpos.mpr (mul_nonneg A.bound.choose_spec.1 (Nat.cast_nonneg _))

theorem H_bound (i : A.J) (a : inside (A.U i)) :
    wt₁ p r a.val + A.loss r ≤ wt₂ p r ((A.chart i).cone a) := by
  unfold wt₁ wt₂ loss
  rw [← sub_eq_add_neg,← sub_mul]
  exact mul_le_mul_of_nonneg_right (cone_loss (A.lifts i) (A.bound.choose_spec.2 i) _ _)
    (Nat.cast_nonneg _)

theorem K_bound (i : A.J) (x : ↥(A.U i)) :
    wt₀ p r x.val + A.loss r ≤ wt₁ p r ((A.chart i).fromPoint x) := by
  unfold wt₀ wt₁ loss
  rw [← sub_eq_add_neg,← sub_mul]
  exact mul_le_mul_of_nonneg_right
    (edge_loss (A.lifts i) (A.bound.choose_spec.2 i) ((A.chart i).fromPoint_inside x))
    (Nat.cast_nonneg _)

theorem paths_bound (i j : A.J) (x : ↥(A.U i ∩ A.U j)) :
    wt₀ p r x.val + A.loss r ≤ wt₁ p r (A.toRoot x) := by
  unfold wt₀ wt₁ loss
  rw [← sub_eq_add_neg,← sub_mul]
  exact mul_le_mul_of_nonneg_right
    (edge_loss (A.lifts i) (A.bound.choose_spec.2 i) ((A.toRoot_inside x).trans inter_subset_left))
    (Nat.cast_nonneg _)

def H (i : A.J) : Operator (wt₁ p r) (wt₂ p r) (A.loss r) :=
  sparseColumn (A.chart i).cone 1 HahnSeries.order_one (A.H_bound r i)

def K (i : A.J) : Operator (wt₀ p r) (wt₁ p r) (A.loss r) :=
  sparseColumn (A.chart i).fromPoint (-1) (by simp) (A.K_bound r i)

def paths (i j : A.J) : Operator (wt₀ p r) (wt₁ p r) (A.loss r) :=
  sparseColumn (fun x : ↥(A.U i ∩ A.U j) => A.toRoot x) (-1) (by simp) (A.paths_bound r i j)

theorem H_atom (i : A.J) (a : inside (A.U i)) :
    (A.H r i).linear (atom (wt₁ p r) a.val) = atom (wt₂ p r) ((A.chart i).cone a) := by
  rw [H,sparseColumn_atom _ _ _ _ a,one_smul]

theorem K_atom (i : A.J) (x : ↥(A.U i)) :
    (A.K r i).linear (atom (wt₀ p r) x.val) = -atom (wt₁ p r) ((A.chart i).fromPoint x) := by
  rw [K,sparseColumn_atom _ _ _ _ x]
  exact neg_one_smul Coeff (atom (wt₁ p r) ((A.chart i).fromPoint x))

theorem paths_atom (i j : A.J) (x : ↥(A.U i ∩ A.U j)) :
    (A.paths r i j).linear (atom (wt₀ p r) x.val) = -atom (wt₁ p r) (A.toRoot x) := by
  rw [paths,sparseColumn_atom _ _ _ _ x]
  exact neg_one_smul Coeff (atom (wt₁ p r) (A.toRoot x))

end GoodCover
end
end WildKnot.Energy
