import Quadrisecants.GridSupportSubdivision
import Quadrisecants.PolygonGroupWeight

/-! Orient each grid edge as the segment between its endpoints.
A square boundary is the difference of two triangle boundaries.
Bisecting an edge changes its polygonal chain by a degenerate triangle. -/

namespace Quadrisecants.LiftedSplit.Grid.Polygon
open Set Finsupp
noncomputable section

variable {n : ℕ} {U : Set Space}

def pair (n : ℕ) (e : Edge) := (vertex n e.2, vertex n (tip e))

def realize (n : ℕ) : (Edge →₀ ℤ) →ₗ[ℤ] PolygonGroup.Chain Space :=
  lmapDomain ℤ ℤ (pair n)

theorem realize_single (n : ℕ) (e : Edge) (c : ℤ) :
    realize n (single e c) = single (pair n e) c := by
  rw [realize,lmapDomain_apply,mapDomain_single]

theorem boundary_realize (n : ℕ) (w : Edge →₀ ℤ) :
    PolygonGroup.boundary (realize n w) = lmapDomain ℤ ℤ (vertex n) (edgeBoundary w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => rw [map_add,map_add,hu,hv,map_add,map_add]
  | single e c =>
    rw [realize_single,PolygonGroup.boundary_single,edgeBoundary_single,map_sub,
      lmapDomain_apply,lmapDomain_apply,mapDomain_single,mapDomain_single]
    rfl

theorem start_mem (n : ℕ) (e : Edge) : vertex n e.2 ∈ edgeCell n e :=
  vertexCell_edge n e rfl

theorem end_mem (n : ℕ) (e : Edge) : vertex n (tip e) ∈ edgeCell n e :=
  tipCell_edge n e rfl

theorem segment_sub (n : ℕ) (e : Edge) :
    segment ℝ (pair n e).1 (pair n e).2 ⊆ edgeCell n e :=
  (edgeCell_convex n e).segment_subset (start_mem n e) (end_mem n e)

theorem supported {w : Edge →₀ ℤ} (h : SupportedIn (edgeCell n) U w) :
    PolygonGroup.Supported U (realize n w) := by
  classical
  intro q hq
  have e : mapDomain (pair n) w q ≠ 0 := hq
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (mapDomain_support (mem_support_iff.mpr e))
  exact (segment_sub n a).trans (h a (mem_support_iff.mp ha))

theorem cycle {w : Edge →₀ ℤ} (h : SupportedIn (edgeCell n) U w) (e : edgeBoundary w = 0) :
    realize n w ∈ PolygonGroup.cycles U :=
  ⟨supported h,by rw [boundary_realize,e,map_zero]⟩

theorem triangle {V : Set Space} (cv : Convex ℝ V) (sub : V ⊆ U)
    {x y z : Space} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ V) :
    PolygonGroup.face x y z ∈ PolygonGroup.boundaries U :=
  PolygonGroup.face_mem ((convexHull_min
    (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))) cv).trans sub)

theorem square (a : Axis) (p : Cube) (sub : faceCell n (a,p) ⊆ U) :
    realize n (faceBoundary (single (a,p) 1)) ∈ PolygonGroup.boundaries U := by
  let W := faceCell n (a,p)
  have b : a.next ≠ a := by cases a <;> decide
  have c : a.prev ≠ a := by cases a <;> decide
  have bc : a.next ≠ a.prev := by cases a <;> decide
  have we : edgeCell n (a.next,tip (a.prev,p)) ⊆ W := by
    have h := edgeCell_face_below n b bc c.symm (tip (a.prev,p))
    rwa [below_tip] at h
  have hp : vertex n p ∈ W := edgeCell_face n b p (start_mem n (a.next,p))
  have hb := edgeCell_face n b p (end_mem n (a.next,p))
  have hc := edgeCell_face n c p (end_mem n (a.prev,p))
  have hd := we (end_mem n (a.next,tip (a.prev,p)))
  have cv := faceCell_convex n (a,p)
  have h := (PolygonGroup.boundaries U).sub_mem (triangle cv sub hp hc hd)
    (triangle cv sub hp hb hd)
  convert h using 1
  simp only [faceBoundary_single,map_sub,realize_single,pair,PolygonGroup.face,
    tip_comm a.prev a.next p]
  abel

theorem bisection (a : Axis) (p : Cube) (sub : edgeCell n (a,p) ⊆ U) :
    realize (n+1) (refineEdge (single (a,p) 1)) - realize n (single (a,p) 1) ∈
      PolygonGroup.boundaries U := by
  have m := edgeCell_first n a p (end_mem (n+1) (a,corner p))
  simp only [refineEdge_single,map_add,realize_single,pair,tip_tip_corner,vertex_corner]
  exact triangle (edgeCell_convex n (a,p)) sub (start_mem n (a,p)) m (end_mem n (a,p))

theorem mem_of_units {A B : Type*} [AddCommGroup B] (d : (A →₀ ℤ) →+ B)
    (L : AddSubgroup B) {w : A →₀ ℤ}
    (h : ∀ i, w i ≠ 0 → d (single i 1) ∈ L) : d w ∈ L := by
  rw [← sum_single w,map_finsuppSum,Finsupp.sum]
  apply AddSubgroup.sum_mem
  intro i hi
  have eq : single i (w i) = w i • (single i 1 : A →₀ ℤ) := by
    rw [smul_single,smul_eq_mul,mul_one]
  rw [eq,map_zsmul]
  exact L.zsmul_mem (h i (mem_support_iff.mp hi)) _

theorem realizes_boundary {w : Face →₀ ℤ} (h : SupportedIn (faceCell n) U w) :
    realize n (faceBoundary w) ∈ PolygonGroup.boundaries U :=
  mem_of_units ((realize n).comp faceBoundary).toAddMonoidHom _
    (w := w) (fun ⟨a,p⟩ hp => square a p (h _ hp))

theorem realizes_refinement {w : Edge →₀ ℤ} (h : SupportedIn (edgeCell n) U w) :
    realize (n+1) (refineEdge w) - realize n w ∈ PolygonGroup.boundaries U :=
  mem_of_units (((realize (n+1)).comp refineEdge - realize n).toAddMonoidHom) _
    (w := w) (fun ⟨a,p⟩ hp => bisection a p (h _ hp))

theorem reduce_refinement {w : Edge →₀ ℤ} (h : SupportedIn (edgeCell n) U w) :
    PolygonGroup.reduce U (realize (n+1) (refineEdge w)) =
      PolygonGroup.reduce U (realize n w) :=
  (PolygonGroup.reduce_eq _ _).mpr (realizes_refinement h)

end
end Quadrisecants.LiftedSplit.Grid.Polygon
