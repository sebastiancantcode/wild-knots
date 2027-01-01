import Quadrisecants.GridPolygonBox
import Quadrisecants.GridPolygonPrimitive
import Mathlib.Analysis.Convex.Topology

/-! Integration of local grid increments assigns a grid class to each
segment. For a fixed polygonal relation, its value vanishes at all fine
enough meshes. The assignment reads subdivided grid edges exactly. -/

namespace Quadrisecants.LiftedSplit.Grid.Polygon
open Set Finsupp Filter
noncomputable section

variable {n m : ℕ} {K U : Set Space} {x y z : Space}

def approx (n : ℕ) (U : Set Space) : PolygonGroup.Chain Space →ₗ[ℤ] Rel n U :=
  linearCombination ℤ (fun e => integrate (short n U) e.1 e.2)

theorem approx_unit (n : ℕ) (U : Set Space) (x y : Space) :
    approx n U (single (x,y) 1) = integrate (short n U) x y := by
  rw [approx,linearCombination_single,one_smul]

theorem approx_triangle (cv : Convex ℝ K) (h : Inside n K U)
    (hx : x ∈ K) (hy : y ∈ K) (hz : z ∈ K) :
    approx n U (PolygonGroup.face x y z) = 0 := by
  simp only [PolygonGroup.face,map_sub,map_add,approx_unit]
  exact sub_eq_zero.mpr (integrate_triangle (short n U) cv h.local_short hx hy hz)

def vanishes (U : Set Space) : AddSubgroup (PolygonGroup.Chain Space) where
  carrier := {c | ∀ᶠ n in atTop, approx n U c = 0}
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  add_mem' := by
    intro a b ha hb
    change ∀ᶠ n in atTop, approx n U a = 0 at ha
    change ∀ᶠ n in atTop, approx n U b = 0 at hb
    exact (ha.and hb).mono fun n h => by rw [map_add,h.1,h.2,zero_add]
  neg_mem' := by
    intro a ha
    change ∀ᶠ n in atTop, approx n U a = 0 at ha
    exact ha.mono fun n h => by rw [map_neg,h,neg_zero]

theorem boundaries_vanish (op : IsOpen U) :
    PolygonGroup.boundaries U ≤ vanishes U := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,y,z,h,rfl⟩
  have hk := (show ({x,y,z} : Set Space).Finite by simp).isCompact_convexHull ℝ
  exact (inside_eventually hk op h).mono fun _ hn =>
    approx_triangle (convex_convexHull ℝ _) hn (subset_convexHull _ _ (by simp))
      (subset_convexHull _ _ (by simp)) (subset_convexHull _ _ (by simp))

theorem eq_of_units {A B : Type*} [AddCommGroup B] (f g : (A →₀ ℤ) →+ B)
    {w : A →₀ ℤ} (h : ∀ i, w i ≠ 0 → f (single i 1) = g (single i 1)) :
    f w = g w :=
  sub_eq_zero.mp (mem_of_units (f-g) ⊥ (w := w) fun i hi => sub_eq_zero.mpr (h i hi))

theorem approx_cell {p : Cube} (sub : cell n p ⊆ U) (hx : x ∈ cell n p) (hy : y ∈ cell n p) :
    integrate (short n U) x y = short n U x y := by
  let v := fun z => route n U p (locate n z)
  have ev : ∀ x ∈ cell n p, ∀ y ∈ cell n p, short n U x y = v y - v x :=
    fun _ hu _ hv => route_eq sub (vert_locate hu) (vert_locate hv)
  exact (integrate_eq (short n U) (cell_convex n p) v ev hx hy).trans (ev _ hx _ hy).symm

theorem approx_realize (h : Inside n K U) {w : Edge →₀ ℤ}
    (hw : SupportedIn (edgeCell n) K w) : approx n U (realize n w) = red n U w := by
  apply eq_of_units ((approx n U).comp (realize n)).toAddMonoidHom (red n U)
  rintro ⟨a,p⟩ hp
  have hl := edgeCell_cell n (a,p) (start_mem n (a,p))
  have hr := edgeCell_cell n (a,p) (end_mem n (a,p))
  have sub := h _ ⟨_,hl,hw _ hp (start_mem n (a,p))⟩
  change approx n U (realize n (single (a,p) 1)) = _
  rw [realize_single,pair,approx_unit,approx_cell sub hl hr,short,locate_vertex,locate_vertex]
  exact route_tip _ _ a p

theorem approx_refinement (h : Inside n K U) {w : Edge →₀ ℤ}
    (hw : SupportedIn (edgeCell m) K w) :
    approx n U (realize (m+1) (refineEdge w)) = approx n U (realize m w) := by
  apply eq_of_units ((approx n U).comp ((realize (m+1)).comp refineEdge)).toAddMonoidHom
    ((approx n U).comp (realize m)).toAddMonoidHom
  rintro ⟨a,p⟩ hp
  change approx n U (realize (m+1) (refineEdge (single (a,p) 1))) =
    approx n U (realize m (single (a,p) 1))
  have hm := edgeCell_first m a p (end_mem (m+1) (a,corner p))
  rw [← sub_eq_zero,← map_sub]
  simp only [refineEdge_single,map_add,realize_single,pair,tip_tip_corner,vertex_corner]
  exact approx_triangle (edgeCell_convex m (a,p)) (h.mono (hw _ hp))
    (start_mem m (a,p)) hm (end_mem m (a,p))

theorem injective (op : IsOpen U) (f : ℕ → Edge →₀ ℤ)
    (h : ∀ᶠ n in atTop, f (n+1) = refineEdge (f n) ∧ SupportedIn (edgeCell n) U (f n) ∧
      PolygonGroup.reduce U (realize n (f n)) = 0) :
    ∀ᶠ n in atTop, ∃ v, SupportedIn (faceCell n) U v ∧ faceBoundary v = f n := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  let K := chainSupport (edgeCell m) (f m)
  have hk : IsCompact K := compact_chainSupport (edgeCell_compact m) _
  have sub : K ⊆ U := (supportedIn_iff _).mp (hm m le_rfl).2.1
  have same (i : ℕ) (hi : m ≤ i) : SupportedIn (edgeCell i) K (f i) := by
    apply (supportedIn_iff _).mpr
    rw [chainSupport_eventually edgeCell refineEdge chainSupport_refineEdge
      (f := f) (fun j hj => (hm j hj).1) i hi]
  have b : ∀ᶠ n in atTop, approx n U (realize m (f m)) = 0 :=
    boundaries_vanish op ((PolygonGroup.reduce_zero _).mp (hm m le_rfl).2.2)
  filter_upwards [eventually_ge_atTop m,inside_eventually hk op sub,b] with n hn kn bn
  apply (red_zero _).mp
  rw [← approx_realize kn (same n hn)]
  suffices ∀ i ≥ m, approx n U (realize i (f i)) = 0 from this n hn
  intro i hi
  induction i,hi using Nat.le_induction with
  | base => exact bn
  | succ i hi ih => rw [(hm i hi).1,approx_refinement kn (same i hi),ih]

end
end Quadrisecants.LiftedSplit.Grid.Polygon

