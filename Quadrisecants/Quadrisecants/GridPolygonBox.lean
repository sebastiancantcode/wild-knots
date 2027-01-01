import Quadrisecants.GridPolygonSurjective
import Quadrisecants.LiftedSplitApprox

/-! Read short walks as integral chains modulo supported square
boundaries. Within one cube every short walk reads as a difference of
potentials, and rounding to the lower grid vertex has this property
locally near all points of the given set. -/

namespace Quadrisecants.LiftedSplit.Grid.Polygon
open Set Finsupp Twist
open scoped Topology
noncomputable section

variable {n : ℕ} {K U : Set Space} {p q : Cube}

def bounds (n : ℕ) (U : Set Space) : AddSubgroup (Edge →₀ ℤ) :=
  (supportSubgroup (faceCell n) U).map faceBoundary.toAddMonoidHom

abbrev Rel (n : ℕ) (U : Set Space) := (Edge →₀ ℤ) ⧸ bounds n U

def red (n : ℕ) (U : Set Space) : (Edge →₀ ℤ) →+ Rel n U :=
  QuotientAddGroup.mk' _

theorem red_zero (w : Edge →₀ ℤ) : red n U w = 0 ↔
    ∃ v, SupportedIn (faceCell n) U v ∧ faceBoundary v = w :=
  QuotientAddGroup.eq_zero_iff w

def read (n : ℕ) (U : Set Space) : Word →* Multiplicative (Rel n U) :=
  FreeGroup.lift (fun e => Multiplicative.ofAdd (red n U (single e 1)))

theorem read_square (f : Face) (hf : f ∈ (region n U).faces) :
    read n U (first f) = read n U (second f) := by
  obtain ⟨a,b⟩ := f
  simp only [read,first,second,cornerPath,map_mul,FreeGroup.lift_apply_of]
  apply Multiplicative.toAdd.injective
  change red n U (single (a.prev,b) 1) + red n U (single (a.next,tip (a.prev,b)) 1) =
    red n U (single (a.next,b) 1) + red n U (single (a.prev,tip (a.next,b)) 1)
  rw [← map_add,← map_add,← sub_eq_zero,← map_sub,red_zero]
  refine ⟨single (a,b) 1,unit_supported hf,?_⟩
  rw [faceBoundary_single]
  abel

theorem box_of_cell (sub : cell n p ⊆ U) : Box (region n U).faces p := by
  refine ⟨fun a => (faceCell_cell n (a,p)).trans sub,?_⟩
  intro a
  have h := faceCell_below n (a,tip (a,p))
  rw [below_tip] at h
  exact h.trans sub

def route (n : ℕ) (U : Set Space) (p q : Cube) : Rel n U :=
  Multiplicative.toAdd (read n U (walk p q))

theorem route_eq {b : Cube} (sub : cell n b ⊆ U) (hp : Vert b p) (hq : Vert b q) :
    route n U p q = route n U b q - route n U b p := by
  have h := (box_of_cell sub).walk_eq hp hq
  rw [← map_mul] at h
  have e := (project_eq.mp h).eval (read n U) read_square
  rw [map_mul] at e
  rw [eq_sub_iff_add_eq,add_comm]
  exact congrArg Multiplicative.toAdd e

theorem route_tip (n : ℕ) (U : Set Space) (a : Axis) (p : Cube) :
    route n U p (tip (a,p)) = red n U (single (a,p) 1) := by
  have eq : walk p (tip (a,p)) = FreeGroup.of (a,p) := by
    obtain ⟨i,j,k⟩ := p
    cases a <;> simp [walk,leg,tip]
  rw [route,eq,read,FreeGroup.lift_apply_of]
  rfl

theorem locate_vertex (n : ℕ) (p : Cube) : locate n (vertex n p) = p := by
  have h : (2:ℝ)^n ≠ 0 := by positivity
  apply coord_injective
  ext i
  simp [locate,vertex,div_mul_cancel₀ _ h]

theorem vert_locate {x : Space} (hx : x ∈ cell n p) : Vert p (locate n x) := by
  have t (i : Fin 3) : coord (locate n x) i = coord p i ∨
      coord (locate n x) i = coord p i + 1 := by
    obtain ⟨lo,hi⟩ := mem_cell.mp hx i
    have a := Int.le_floor.mpr lo
    have b : ⌊x i * 2^n⌋ ≤ coord p i + 1 := by
      exact_mod_cast (Int.floor_le _).trans hi
    rw [locate,coord_fromCoord]
    omega
  exact ⟨t 0,t 1,t 2⟩

def short (n : ℕ) (U : Set Space) (x y : Space) : Rel n U :=
  route n U (locate n x) (locate n y)

theorem Inside.local_short (h : Inside n K U) :
    ∀ a ∈ K, ∃ v : Space → Rel n U, ∃ s ∈ 𝓝 a,
      ∀ x ∈ s, ∀ y ∈ s, short n U x y = v y - v x := by
  intro a ha
  have sub := h _ ⟨a,mem_anchor n a,ha⟩
  refine ⟨fun x => route n U (anchor n a) (locate n x), Twist.star n a,
    isOpen_interior.mem_nhds (mem_star n a),?_⟩
  exact fun _ hx _ hy => route_eq sub (star_vert hx) (star_vert hy)

end
end Quadrisecants.LiftedSplit.Grid.Polygon

