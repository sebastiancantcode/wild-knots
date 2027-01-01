import Quadrisecants.SourceAtlasDisp

/-!
# From source affine coordinates to the atlas of lifted origins

Each source chart is used only on its given open set. The coordinate
over a point of the kernel torsor is obtained by subtracting that
point's displacement from the chart origin.
-/

namespace Quadrisecants.Trace.Source
open Set Filter Topology
open scoped Topology
noncomputable section

variable {X Y ι M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}
  (A : Source f U g q d) (hf : Continuous f) (H : System U (fun i j y => ⇑(g i j y))) {i j k : ι}


variable (hker : ∀ i j y, y ∈ U i → y ∈ U j → ∀ v : q.ker, q (g i j y v.val) = 0)

def atlas : Atlas f U g q d where
  opens := H.opens
  cover := H.cover
  T := A.Point H
  top _ := inferInstance
  π _ := Point.x
  chart _ := A.local_x H
  onto _ x hx := ⟨⟨x, hx, 0⟩, rfl⟩
  hom _ := A.homogeneous_x H
  diff _ _ := disp
  constant := A.disp_parallel H hf
  projects _ _ t u e := disp_project t u e hker
  chain _ _ _ t u w e e' := disp_chain t u w e e'

variable {A H} {W : Set Y} {s : A.κ → X → M}
  (sec : Origin id A.V (fun a b x => g (A.τ a) (A.τ b) (f x)) A.b (f ⁻¹' W) s)

def value (s : A.κ → X → M) (t : A.Point H i) : M := s t.base t.x - t.v.val

include sec in
theorem value_shift (t : A.Point H i) (u : A.Point H j) (e : t.x = u.x) (hw : f t.x ∈ W) :
    value s t = disp t u + g i j (f t.x) (value s u) := by
  have h : s t.base t.x = A.b t.base u.base t.x +
      g (A.τ t.base) (A.τ u.base) (f t.x) (s u.base t.x) :=
    sec.compat t.base u.base t.x t.here (e.symm ▸ u.here) hw
  rw [t.base.property, u.base.property] at h
  unfold value disp
  rw [← e, h, map_sub]
  abel

include sec in
theorem value_chart (t : A.Point H i) (a : A.Chart i) (ha : t.x ∈ A.V a)
    (hw : f t.x ∈ W) : value s t = s a t.x - t.coord a := by
  have h : s a t.x = A.b a t.base t.x +
      g (A.τ a) (A.τ t.base) (f t.x) (s t.base t.x) :=
    sec.compat a t.base t.x ha t.here hw
  rw [a.property, t.base.property, H.self i _ t.mem] at h
  rw [value, h, Point.coord, add_sub_add_left_eq_sub]

include sec in
theorem value_parallel (i : ι) :
    Parallel ((f ∘ (Point.x : A.Point H i → X)) ⁻¹' W) (value s) := by
  let Z := ↥((f ∘ (Point.x : A.Point H i → X)) ⁻¹' W)
  have cx : Continuous (fun t : Z => t.val.x) := (A.cont_x H).comp continuous_subtype_val
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun t => ?_
  have near := (continuous_subtype_val.tendsto t).eventually (A.fixed_near H t.val)
  have ev : ∀ᶠ u : Z in 𝓝 t, u.val.x ∈ A.V t.val.base ∩ f ⁻¹' W :=
    near.mono fun u h => ⟨h.1, u.property⟩
  have hp : Parallel (A.V t.val.base ∩ f ⁻¹' W) (s t.val.base) := sec.parallel _
  filter_upwards [near, parallel_near hp cx ev] with u hu he
  change value s u.val = value s t.val
  rw [value_chart sec _ _ hu.1 u.property, hu.2, he]
  rfl

variable (A H)

theorem trivial {W : Set Y} (sectionOn : A.SectionOn W) :
    Nonempty ((A.atlas hf H hker).Trivial W) := by
  obtain ⟨s, sec⟩ := sectionOn
  exact ⟨⟨fun _ => value s, fun i => value_parallel (H := H) sec i,
    fun _ _ t u e hw => value_shift (H := H) sec t u e hw⟩⟩

end
end Quadrisecants.Trace.Source
