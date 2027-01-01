import Quadrisecants.LiftedSplitCorner
import Quadrisecants.LiftedSplitRegion
import Quadrisecants.VanKampenPrimitive
import Mathlib.Topology.Subpath

/-!
# Rounding continuous paths to edge words

At a point of the grid, all incident cubes have their initial vertices
on one common cube. On a sufficiently small neighborhood, rounding
therefore takes values among its eight vertices. The local square
relations give a primitive on such neighborhoods.
-/

namespace Quadrisecants.LiftedSplit.Grid.Twist
open Set Filter unitInterval VanKampen
open scoped Topology
noncomputable section

def anchor (n : ℕ) (x : Space) :=
  fromCoord (fun i => ⌈x i * 2^n⌉ - 1)

theorem mem_anchor (n : ℕ) (x : Space) : x ∈ cell n (anchor n x) := by
  rw [mem_cell,anchor,coord_fromCoord]
  intro i
  push_cast
  constructor <;> linarith [Int.le_ceil (x i * 2^n), Int.ceil_lt_add_one (x i * 2^n)]

theorem incident_vert {n : ℕ} {x : Space} {p : Cube}
    (h : x ∈ cell n p) : Vert (anchor n x) p := by
  have t (i : Fin 3) : coord p i = coord (anchor n x) i ∨
      coord p i = coord (anchor n x) i + 1 := by
    obtain ⟨lo,hi⟩ := mem_cell.mp h i
    have a : coord p i ≤ ⌈x i * 2^n⌉ := by exact_mod_cast lo.trans (Int.le_ceil _)
    have b : ⌈x i * 2^n⌉ ≤ coord p i + 1 := Int.ceil_le.mpr (by simpa using hi)
    rw [anchor,coord_fromCoord]
    omega
  exact ⟨t 0,t 1,t 2⟩

def star (n : ℕ) (x : Space) : Set Space :=
  interior {y | ∀ p, y ∈ cell n p → x ∈ cell n p}

theorem mem_star (n : ℕ) (x : Space) : x ∈ star n x :=
  mem_interior_iff_mem_nhds.mpr (eventually_incident n x)

theorem star_vert {n : ℕ} {x y : Space} (hy : y ∈ star n x) :
    Vert (anchor n x) (locate n y) :=
  incident_vert (interior_subset hy _ (mem_locate n y))

def jump (n : ℕ) (x y : Space) : Word := walk (locate n x) (locate n y)

def rule (n : ℕ) (U : Set Face) (p : C(I, Space)) : Q U :=
  (project U (jump n (p 0) (p 1)))⁻¹

def potential (n : ℕ) (U : Set Face) (x y : Space) : Q U :=
  (project U (walk (anchor n x) (locate n y)))⁻¹

variable {n : ℕ} {U : Set Face}

theorem rule_exact {Y : Type*} [TopologicalSpace Y] (f : C(Y, Space)) (x : Space)
    (h : Box U (anchor n x)) :
    ExactOn (rule n U) f (potential n U x ∘ f) (f ⁻¹' star n x) := by
  intro p hp
  exact (mul_inv_rev _ _).symm.trans (congrArg Inv.inv (h.walk_eq
    (star_vert (show f (p 0) ∈ star n x from hp 0))
    (star_vert (show f (p 1) ∈ star n x from hp 1))))

theorem rule_primitive {Y : Type*} [TopologicalSpace Y] [LocallyPathConnectedSpace Y]
    [SimplyConnectedSpace Y] (f : C(Y, Space)) (h : ∀ y, Box U (anchor n (f y))) :
    ∃ d, Primitive (rule n U) f d :=
  primitive_of_cover (U := fun y => f ⁻¹' star n (f y))
    (v := fun y => potential n U (f y) ∘ f)
    (fun _ => isOpen_interior.preimage f.continuous)
    (fun y => ⟨y,mem_star n (f y)⟩) (fun y => rule_exact f _ (h y))

/-- A finite subdivision, recorded only through the word it traces. -/
inductive Traces (n : ℕ) (p : I → Space) : I → I → Word → Prop
  | short (s t : I) (le : s ≤ t) (u : I) (h : ∀ a ∈ Icc s t, p a ∈ star n (p u)) :
      Traces n p s t (jump n (p s) (p t))
  | join {s t u v w} : Traces n p s t v → Traces n p t u w → Traces n p s u (v*w)

theorem traces_exist (n : ℕ) (p : C(I, Space)) : ∃ w, Traces n p 0 1 w := by
  obtain ⟨t,ht,mono,⟨m,hm⟩,part⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun a : I => p ⁻¹' star n (p a))
      (fun _ => isOpen_interior.preimage p.continuous)
      (fun a _ => mem_iUnion.mpr ⟨a,mem_star n (p a)⟩)
  have step (i : ℕ) : ∃ w, Traces n p (t 0) (t i) w := by
    induction i with
    | zero =>
      refine ⟨_, .short _ _ le_rfl (t 0) ?_⟩
      intro a ha
      rw [le_antisymm ha.2 ha.1]
      exact mem_star _ _
    | succ i ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨a,ha⟩ := part i
      exact ⟨_,.join hw (.short _ _ (mono (Nat.le_succ i)) a (fun _ hx => ha hx))⟩
  simpa only [ht, hm m le_rfl] using step m

end
end Quadrisecants.LiftedSplit.Grid.Twist
