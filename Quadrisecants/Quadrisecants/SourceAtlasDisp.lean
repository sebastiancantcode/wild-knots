import Quadrisecants.SourceAtlasTopology
import Mathlib.Tactic.Abel

/-! Displacements between origins over different target charts.
Changing the chosen source charts preserves these displacements.
This gives local constancy on the space of matched pairs. -/

namespace Quadrisecants.Trace.Source
open Set Filter Topology
open scoped Topology
noncomputable section

variable {X Y ι M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}
  (A : Source f U g q d) (H : System U (fun i j y => ⇑(g i j y))) {i j k : ι}


variable {A H}

/-- Coordinate of the second point relative to the first. -/
def disp (t : A.Point H i) (u : A.Point H j) : M :=
  A.b t.base u.base t.x + g i j (f t.x) u.v.val - t.v.val

theorem disp_chart (t : A.Point H i) (u : A.Point H j) (e : t.x = u.x)
    (a : A.Chart i) (b : A.Chart j) (ha : t.x ∈ A.V a) (hb : u.x ∈ A.V b) :
    disp t u = A.b a b t.x + g i j (f t.x) (u.coord b) - t.coord a := by
  have hc : t.x ∈ A.V u.base := e.symm ▸ u.here
  have h₁ := A.same H a t.base u.base ha t.here hc
  have h₂ := A.chain a b u.base ha (e.symm ▸ hb) hc
  unfold disp Point.coord
  rw [← e, map_add, ← add_assoc, ← h₂, h₁]
  abel

theorem disp_project (t : A.Point H i) (u : A.Point H j) (e : t.x = u.x)
    (hker : ∀ i j y, y ∈ U i → y ∈ U j → ∀ v : q.ker, q (g i j y v.val) = 0) :
    q (disp t u) = d i j (f t.x) := by
  have hu : t.x ∈ A.V u.base := e.symm ▸ u.here
  rw [disp, map_sub, map_add, A.project t.base u.base t.here hu,
    hker i j _ t.mem (A.maps u.base hu) u.v, LinearMap.mem_ker.mp t.v.property,
    add_zero, sub_zero]

theorem disp_chain (t : A.Point H i) (u : A.Point H j) (w : A.Point H k)
    (e : t.x = u.x) (e' : u.x = w.x) :
    disp t w = disp t u + g i j (f t.x) (disp u w) := by
  have hu : t.x ∈ A.V u.base := e.symm ▸ u.here
  have hw : t.x ∈ A.V w.base := (e.trans e').symm ▸ w.here
  unfold disp
  rw [← e, A.chain t.base u.base w.base t.here hu hw, map_sub, map_add,
    H.comp i j k _ t.mem (A.maps u.base hu) (A.maps w.base hw)]
  abel

variable (A H)

theorem disp_parallel (hf : Continuous f) (i j : ι) :
    Parallel (matched (Point.x : A.Point H i → X) (Point.x : A.Point H j → X))
      (Function.uncurry disp) := by
  let Z := ↥(matched (Point.x : A.Point H i → X) (Point.x : A.Point H j → X))
  let l : Z → A.Point H i := fun p => p.val.1
  let r : Z → A.Point H j := fun p => p.val.2
  have cl : Continuous l := continuous_subtype_val.fst
  have cr : Continuous r := continuous_subtype_val.snd
  have cx : Continuous (fun p => (l p).x) := (A.cont_x H).comp cl
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
  have left := (cl.tendsto z).eventually (A.fixed_near H (l z))
  have right := (cr.tendsto z).eventually (A.fixed_near H (r z))
  have ev : ∀ᶠ w in 𝓝 z, (l w).x ∈ A.V (l z).base ∩ A.V (r z).base := by
    filter_upwards [left, right] with w hl hr
    exact ⟨hl.1, (show (l w).x = (r w).x from w.property).symm ▸ hr.1⟩
  have ev' : ∀ᶠ w in 𝓝 z, f (l w).x ∈ U i ∩ U j :=
    ev.mono fun _ h => ⟨A.maps _ h.1, A.maps _ h.2⟩
  have hp : Parallel (A.V (l z).base ∩ A.V (r z).base) (A.b (l z).base (r z).base) :=
    A.lifts.parallel _ _
  filter_upwards [left, right, parallel_near hp cx ev,
    parallel_near (H.parallel i j (r z).v.val) (hf.comp cx) ev'] with w hl hr h₁ h₂
  change disp (l w) (r w) = disp (l z) (r z)
  change g i j (f (l w).x) (r z).v.val = g i j (f (l z).x) (r z).v.val at h₂
  rw [disp_chart _ _ w.property _ _ hl.1 hr.1, hl.2, hr.2, h₁, h₂]
  rfl

end
end Quadrisecants.Trace.Source
