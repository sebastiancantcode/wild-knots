import Quadrisecants.Source

/-! Coordinates of the origins over a fixed target chart. The underlying
set uses one arbitrary chart at each point. Changes between charts over
the same target index are translations by vectors in the kernel. -/

namespace Quadrisecants.Trace.Source
open Set Filter Topology
open scoped Topology
noncomputable section

variable {X Y ι M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}
  (A : Source f U g q d) (H : System U (fun i j y => ⇑(g i j y))) {i j k : ι}


abbrev Chart (i : ι) := {a : A.κ // A.τ a = i}

omit [TopologicalSpace Y] in
theorem maps (a : A.Chart i) {x : X} (h : x ∈ A.V a) : f x ∈ U i :=
  a.property ▸ A.sub a x h

omit [TopologicalSpace Y] in
theorem chain (a : A.Chart i) (b : A.Chart j) (c : A.Chart k) {x : X}
    (ha : x ∈ A.V a) (hb : x ∈ A.V b) (hc : x ∈ A.V c) :
    A.b a c x = A.b a b x + g i j (f x) (A.b b c x) := by
  have h : A.b a c x = A.b a b x + g (A.τ a) (A.τ b) (f x) (A.b b c x) :=
    A.lifts.cocycle a b c x ha hb hc
  rwa [a.property, b.property] at h

omit [TopologicalSpace Y] in
theorem project (a : A.Chart i) (b : A.Chart j) {x : X}
    (ha : x ∈ A.V a) (hb : x ∈ A.V b) : q (A.b a b x) = d i j (f x) := by
  have h : q (A.b a b x) = d (A.τ a) (A.τ b) (f x) := A.lifts.projects a b x ha hb
  rwa [a.property, b.property] at h

include H in
theorem same (a b : A.Chart i) (c : A.Chart j) {x : X}
    (ha : x ∈ A.V a) (hb : x ∈ A.V b) (hc : x ∈ A.V c) :
    A.b a c x = A.b a b x + A.b b c x := by
  rw [A.chain a b c ha hb hc, H.self i _ (A.maps a ha)]

include H in
theorem diagonal (a : A.Chart i) {x : X} (h : x ∈ A.V a) : A.b a a x = 0 :=
  add_left_cancel ((A.same H a a a h h h).symm.trans (add_zero _).symm)

def offset (a b : A.Chart i) {x : X} (ha : x ∈ A.V a) (hb : x ∈ A.V b) : q.ker :=
  ⟨A.b a b x, by
    rw [LinearMap.mem_ker, A.project a b ha hb, ← A.project a a ha ha, A.diagonal H a ha, map_zero]⟩

/-- No continuity of this choice is used. -/
def pick (i : ι) (x : X) (h : f x ∈ U i) : A.Chart i :=
  ⟨(A.cover i x h).choose, (A.cover i x h).choose_spec.1⟩

omit [TopologicalSpace Y] in
theorem pick_mem (i : ι) (x : X) (h : f x ∈ U i) : x ∈ A.V (A.pick i x h) :=
  (A.cover i x h).choose_spec.2

/-- A point of the kernel torsor in the arbitrarily chosen chart. -/
structure Point (A : Source f U g q d) (_H : System U (fun i j y => ⇑(g i j y))) (i : ι) where
  x : X
  mem : f x ∈ U i
  v : q.ker

variable {A H}

def Point.base (t : A.Point H i) := A.pick i t.x t.mem

theorem Point.here (t : A.Point H i) : t.x ∈ A.V t.base := A.pick_mem i t.x t.mem

def Point.coord (t : A.Point H i) (a : A.Chart i) : M := A.b a t.base t.x + t.v.val

theorem Point.coord_base (t : A.Point H i) : t.coord t.base = t.v.val := by
  rw [coord, A.diagonal H t.base t.here, zero_add]

theorem Point.eq_of_coord (a : A.Chart i) {t u : A.Point H i}
    (h : t.x = u.x) (hv : t.coord a = u.coord a) : t = u := by
  obtain ⟨x, hx, v⟩ := t
  obtain ⟨y, hy, w⟩ := u
  change x = y at h
  subst y
  have e : v = w := Subtype.ext (add_left_cancel hv)
  rw [e]

variable (A H)

/-- A sheet of the projection, parametrized by one chart of the
source cover and a fixed kernel coordinate. -/
def put (a : A.Chart i) (v : q.ker) (x : A.V a) : A.Point H i :=
  let h := A.maps a x.property
  ⟨x.val, h, A.offset H (A.pick i x.val h) a (A.pick_mem i x.val h) x.property + v⟩

theorem coord_put (a b : A.Chart i) (v : q.ker) (x : A.V b) (ha : x.val ∈ A.V a) :
    (A.put H b v x).coord a = A.b a b x.val + v.val := by
  let t := A.put H b v x
  change A.b a t.base x.val + (A.b t.base b x.val + v.val) = _
  rw [← add_assoc, ← A.same H a t.base b ha t.here x.property]

theorem coord_put_self (a : A.Chart i) (v : q.ker) (x : A.V a) :
    (A.put H a v x).coord a = v.val := by
  rw [A.coord_put H a a v x x.property, A.diagonal H a x.property, zero_add]

theorem mem_put (t : A.Point H i) (a : A.Chart i) (v : q.ker) :
    t ∈ range (A.put H a v) ↔ t.x ∈ A.V a ∧ t.coord a = v.val := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.property, A.coord_put_self H a v x⟩
  · rintro ⟨h, e⟩
    exact ⟨⟨t.x, h⟩, Point.eq_of_coord a rfl ((A.coord_put_self H a v _).trans e.symm)⟩

theorem put_base (t : A.Point H i) : t ∈ range (A.put H t.base t.v) :=
  (A.mem_put H t t.base t.v).mpr ⟨t.here, t.coord_base⟩

end
end Quadrisecants.Trace.Source
