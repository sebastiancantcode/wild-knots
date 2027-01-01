import Quadrisecants.SourceAtlasPoint

/-! Topology of the kernel torsor. Use the final topology for the
translated source chart sections. Their intersections are open by local
constancy of translations in the source atlas. -/

namespace Quadrisecants.Trace.Source
open Set Filter Topology
open scoped Topology
noncomputable section

variable {X Y ι M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [AddCommGroup M] [Module ℚ M] [AddCommGroup N] [Module ℚ N]
  {f : X → Y} {U : ι → Set Y} {g : ι → ι → Y → (M →ₗ[ℚ] M)}
  {q : M →ₗ[ℚ] N} {d : ι → ι → Y → N}
  (A : Source f U g q d) (H : System U (fun i j y => ⇑(g i j y))) {i j k : ι}


/-- Local constancy along a map whose values eventually lie in the
specified set. In particular this works on a relative section domain. -/
theorem parallel_near {Z B : Type*} [TopologicalSpace Z] {S : Set X} {r : X → B}
    (par : Parallel S r) {F : Z → X} (cont : Continuous F) {z : Z}
    (ev : ∀ᶠ w in 𝓝 z, F w ∈ S) : ∀ᶠ w in 𝓝 z, r (F w) = r (F z) := by
  unfold Parallel at par
  obtain ⟨N, op, hn, eq⟩ := par.exists_open ⟨F z, ev.self_of_nhds⟩
  obtain ⟨O, ho, rfl⟩ := isOpen_induced_iff.mp op
  filter_upwards [ev, (ho.preimage cont).mem_nhds (show z ∈ F ⁻¹' O from hn)] with w hw he
  exact eq ⟨F w, hw⟩ he

instance pointTopology : TopologicalSpace (A.Point H i) :=
  ⨆ (a : A.Chart i) (v : q.ker), TopologicalSpace.coinduced (A.put H a v) inferInstance

theorem point_open (s : Set (A.Point H i)) :
    IsOpen s ↔ ∀ (a : A.Chart i) (v : q.ker), IsOpen (A.put H a v ⁻¹' s) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

theorem open_put (a : A.Chart i) (v : q.ker) : IsOpen (range (A.put H a v)) := by
  refine (A.point_open H _).mpr fun b w => isOpen_iff_mem_nhds.mpr fun x h => ?_
  obtain ⟨ha, he⟩ := (A.mem_put H (A.put H b w x) a v).mp h
  rw [A.coord_put H a b w x ha] at he
  have ev : ∀ᶠ y : A.V b in 𝓝 x, y.val ∈ A.V a ∩ A.V b :=
    (((A.opens a.val).inter (A.opens b.val)).preimage continuous_subtype_val).mem_nhds
      (show x ∈ (Subtype.val : A.V b → X) ⁻¹' (A.V a ∩ A.V b) from ⟨ha, x.property⟩)
  have hpar : Parallel (A.V a ∩ A.V b) (A.b a b) := A.lifts.parallel a b
  filter_upwards [ev, parallel_near hpar continuous_subtype_val ev] with y hy eq
  refine (A.mem_put H (A.put H b w y) a v).mpr ⟨hy.1, ?_⟩
  rw [A.coord_put H a b w y hy.1, eq, he]

theorem cont_x : Continuous (Point.x : A.Point H i → X) := by
  refine continuous_def.mpr fun O ho => (A.point_open H _).mpr fun a v => ?_
  exact ho.preimage continuous_subtype_val

theorem open_x : IsOpenMap (Point.x : A.Point H i → X) := by
  intro s hs
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨x, hx⟩ := A.put_base H t
  have h := (A.point_open H s).mp hs t.base t.v
  have ho := (A.opens t.base).isOpenMap_subtype_val _ h
  have hm : t.x ∈ Subtype.val '' (A.put H t.base t.v ⁻¹' s) :=
    ⟨x, by rwa [mem_preimage, hx], congrArg Point.x hx⟩
  apply mem_of_superset (ho.mem_nhds hm)
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨A.put H t.base t.v y, hy, rfl⟩

theorem local_x : IsLocalHomeomorph (Point.x : A.Point H i → X) := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun t => ?_
  have ho := A.open_put H t.base t.v
  refine ⟨_, ho.mem_nhds (A.put_base H t), isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨(A.cont_x H).comp continuous_subtype_val, ?_, (A.open_x H).comp ho.isOpenMap_subtype_val⟩⟩
  rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
  exact Subtype.ext (congrArg (A.put H t.base t.v) (Subtype.ext h))

variable {A H}

def Point.shift (w : q.ker) (t : A.Point H i) : A.Point H i := ⟨t.x, t.mem, t.v + w⟩

theorem Point.continuous_shift (w : q.ker) : Continuous (shift w : A.Point H i → A.Point H i) := by
  refine continuous_def.mpr fun s hs => (A.point_open H _).mpr fun a v => ?_
  have e : (shift w) ∘ (A.put H a v) = A.put H a (v + w) := by
    funext x
    simp only [Function.comp_apply, shift, put, add_assoc]
  rw [← preimage_comp, e]
  exact (A.point_open H s).mp hs a _

variable (A H)

theorem homogeneous_x : Fiber.Homogeneous (Point.x : A.Point H i → X) := by
  rintro ⟨x, hx, v⟩ ⟨y, hy, w⟩ he
  change x = y at he
  subst y
  refine ⟨Point.shift (w - v), Point.continuous_shift _, fun _ => rfl, ?_⟩
  simp only [Point.shift, add_sub_cancel]

/-- The coordinate in the chosen chart remains fixed in some
neighborhood. The chart is held fixed at the center of the neighborhood. -/
theorem fixed_near (t : A.Point H i) :
    ∀ᶠ u in 𝓝 t, u.x ∈ A.V t.base ∧ u.coord t.base = t.v.val := by
  filter_upwards [(A.open_put H t.base t.v).mem_nhds (A.put_base H t)] with u hu
  exact (A.mem_put H u t.base t.v).mp hu

end
end Quadrisecants.Trace.Source
