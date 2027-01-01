import Quadrisecants.SlideRegion

/-! An excluded point violates at least one of the six strict face
inequalities. Orient the slide toward the cap opposite that face. -/

namespace Quadrisecants.Family.Patch
open Set Slides
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K L U B : Set E} {w : Window K} {P : Patch w L U}

/-- Three pairs of faces between the lower and upper caps. -/
structure Faces (P : Patch w L U) (B : Set E) where
  z : Fin 3 → E →ₗ[ℝ] ℝ
  a : Fin 3 → ℝ
  pos : ∀ i, 0 < a i
  box : ∀ x, x ∈ B ↔ ∀ i, |z i x| < a i
  lower : ∀ i (v : P.R.base), z i (P.mapPoint (v.val, -P.η)) < -a i
  upper : ∀ i (v : P.R.base), a i < z i (P.mapPoint (v.val, P.η))

namespace Faces
variable (M : P.Faces B)

def level (i : Fin 3) : Side → ℝ
  | .up => -M.a i
  | .down => M.a i

theorem inward (i : Fin 3) (s : Side) {x : E} (hx : x ∈ B) :
    s.inward (M.level i s) (M.z i x) := by
  have h := abs_lt.mp ((M.box x).mp hx i)
  cases s
  · exact h.1
  · exact h.2

theorem order (i : Fin 3) (v : P.R.base) :
    M.z i (P.mapPoint (v.val, -P.η)) ≤ M.z i (P.mapPoint (v.val, P.η)) :=
  ((M.lower i v).trans ((neg_lt_self (M.pos i)).trans (M.upper i v))).le

theorem cap (i : Fin 3) (s : Side) (v : P.R.base) :
    s.inward (M.level i s) (M.z i (P.unitBox (v, s.cap))) := by
  cases s with
  | up =>
    change -M.a i < M.z i (P.mapPoint (v.val, P.unitLevel 1))
    rw [unitLevel_one]
    exact (neg_lt_self (M.pos i)).trans (M.upper i v)
  | down =>
    change M.z i (P.mapPoint (v.val, P.unitLevel 0)) < M.a i
    rw [unitLevel_zero]
    exact (M.lower i v).trans (neg_lt_self (M.pos i))

theorem failed {y : E} (hy : y ∉ B) :
    ∃ r : Fin 3 × Side, ¬r.2.inward (M.level r.1 r.2) (M.z r.1 y) := by
  by_contra h
  apply hy
  refine (M.box y).mpr fun i => abs_lt.mpr ⟨?_, ?_⟩
  · exact by_contra fun e => h ⟨(i, .up), e⟩
  · exact by_contra fun e => h ⟨(i, .down), e⟩

variable {J : Set E} (hc : IsClosed J) (hs : J ⊆ L) {y : E} (hy : y ∉ B)

/-- For a closed tail and a point outside the box, choose any violated
face. The point may lie on an edge or corner. -/
def cut : P.Cut (B \ L) :=
  let r := (M.failed hy).choose
  { J := J
    closed := hc
    sub := hs
    side := r.2
    z := M.z r.1
    a := M.level r.1 r.2
    order := M.order r.1
    inward := fun _ hx => M.inward r.1 r.2 hx.1
    cap := M.cap r.1 r.2 }

theorem cut_J : (M.cut hc hs hy).J = J := rfl

theorem cut_out :
    y ∉ inwardRegion (M.cut hc hs hy).side (M.cut hc hs hy).z (M.cut hc hs hy).a U :=
  fun h => (M.failed hy).choose_spec h.2

theorem cut_in (hB : B ⊆ U) :
    B ⊆ inwardRegion (M.cut hc hs hy).side (M.cut hc hs hy).z (M.cut hc hs hy).a U :=
  fun _ hx => ⟨hB hx, M.inward _ _ hx⟩

end Faces
end
end Quadrisecants.Family.Patch
