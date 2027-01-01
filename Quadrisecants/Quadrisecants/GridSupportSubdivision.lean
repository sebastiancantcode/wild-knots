import Quadrisecants.GridSupportBoundary
import Quadrisecants.GridSupportRefine

/-! Dyadic subdivision preserves the geometric support of an integral
chain exactly in each dimension. In particular it respects any support
condition, including containment in a non-open subset of space. -/

namespace Quadrisecants.LiftedSplit.Grid
open Set
open scoped Classical
noncomputable section

variable {n : ℕ} {U : Set Space}

theorem mem_chainSupport {M A : Type*} [AddCommGroup M] {w : A →₀ M} {C : A → Set Space}
    {x : Space} : x ∈ chainSupport C w ↔ ∃ i, w i ≠ 0 ∧ x ∈ C i := by
  simp [chainSupport,Finsupp.mem_support_iff]

theorem chainSupport_refineCube (n : ℕ) (w : Cube →₀ ℤ) :
    chainSupport (cell (n+1)) (refineCube w) = chainSupport (cell n) w := by
  ext x
  rw [mem_chainSupport,mem_chainSupport]
  constructor
  · rintro ⟨q,hq,hx⟩
    exact ⟨parent q,hq,cell_parent n q hx⟩
  · rintro ⟨p,hp,hx⟩
    rw [cell_children] at hx
    obtain ⟨q,hq,h⟩ := mem_iUnion₂.mp hx
    exact ⟨q,by rwa [refineCube_apply,(mem_children ..).mp hq],h⟩

theorem chainSupport_refineFace (n : ℕ) (w : Face →₀ ℤ) :
    chainSupport (faceCell (n+1)) (refineFace w) = chainSupport (faceCell n) w := by
  ext x
  rw [mem_chainSupport,mem_chainSupport]
  constructor
  · rintro ⟨g,hg,hx⟩
    rw [refineFace_apply] at hg
    split at hg
    · rename_i h
      exact ⟨coarse g,hg,faceCell_parent n h hx⟩
    · exact (hg rfl).elim
  · rintro ⟨f,hf,hx⟩
    rw [faceCell_children] at hx
    obtain ⟨g,⟨he,hg⟩,h⟩ := mem_iUnion₂.mp hx
    exact ⟨g,by rwa [refineFace_apply,ite_eq_left he,hg],h⟩

theorem refineEdge_tip_corner (w : Edge →₀ ℤ) (a : Axis) (p : Cube) :
    refineEdge w (a,tip (a,corner p)) = w (a,p) := by
  have h := (tip_corner_iff a p _).mp rfl
  rw [refineEdge_apply,ite_eq_left h.2.1,coarse,← h.1]

theorem chainSupport_refineEdge (n : ℕ) (w : Edge →₀ ℤ) :
    chainSupport (edgeCell (n+1)) (refineEdge w) = chainSupport (edgeCell n) w := by
  ext x
  rw [mem_chainSupport,mem_chainSupport]
  constructor
  · rintro ⟨e,he,hx⟩
    rw [refineEdge_apply] at he
    split at he
    · rename_i h
      exact ⟨coarse e,he,edgeCell_parent n h hx⟩
    · exact (he rfl).elim
  · rintro ⟨⟨a,p⟩,hp,hx⟩
    rw [edgeCell_children] at hx
    rcases hx with h|h
    · exact ⟨(a,corner p),by rwa [refineEdge_corner],h⟩
    · exact ⟨(a,tip (a,corner p)),by rwa [refineEdge_tip_corner],h⟩

theorem chainSupport_refineVertex (n : ℕ) (w : Cube →₀ ℤ) :
    chainSupport (vertexCell (n+1)) (refineVertex w) = chainSupport (vertexCell n) w := by
  ext x
  rw [mem_chainSupport,mem_chainSupport]
  constructor
  · rintro ⟨p,hp,hx⟩
    rw [refineVertex_apply] at hp
    split at hp
    · rename_i h
      exact ⟨parent p,hp,by rwa [← vertexCell_corner,h]⟩
    · exact (hp rfl).elim
  · rintro ⟨p,hp,hx⟩
    exact ⟨corner p,by rwa [refineVertex_corner],by rwa [vertexCell_corner]⟩

theorem supportedIn_refineCube_iff (w : Cube →₀ ℤ) :
    SupportedIn (cell (n+1)) U (refineCube w) ↔ SupportedIn (cell n) U w := by
  rw [supportedIn_iff,supportedIn_iff,chainSupport_refineCube]

theorem SupportedIn.cube_refine {w : Cube →₀ ℤ} (h : SupportedIn (cell n) U w) :
    SupportedIn (cell (n+1)) U (refineCube w) :=
  (supportedIn_refineCube_iff w).mpr h

theorem supportedIn_refineFace_iff (w : Face →₀ ℤ) :
    SupportedIn (faceCell (n+1)) U (refineFace w) ↔ SupportedIn (faceCell n) U w := by
  rw [supportedIn_iff,supportedIn_iff,chainSupport_refineFace]

theorem SupportedIn.face_refine {w : Face →₀ ℤ} (h : SupportedIn (faceCell n) U w) :
    SupportedIn (faceCell (n+1)) U (refineFace w) :=
  (supportedIn_refineFace_iff w).mpr h

theorem supportedIn_refineEdge_iff (w : Edge →₀ ℤ) :
    SupportedIn (edgeCell (n+1)) U (refineEdge w) ↔ SupportedIn (edgeCell n) U w := by
  rw [supportedIn_iff,supportedIn_iff,chainSupport_refineEdge]

theorem SupportedIn.edge_refine {w : Edge →₀ ℤ} (h : SupportedIn (edgeCell n) U w) :
    SupportedIn (edgeCell (n+1)) U (refineEdge w) :=
  (supportedIn_refineEdge_iff w).mpr h

theorem supportedIn_refineVertex_iff (w : Cube →₀ ℤ) :
    SupportedIn (vertexCell (n+1)) U (refineVertex w) ↔ SupportedIn (vertexCell n) U w := by
  rw [supportedIn_iff,supportedIn_iff,chainSupport_refineVertex]

theorem SupportedIn.vertex_refine {w : Cube →₀ ℤ} (h : SupportedIn (vertexCell n) U w) :
    SupportedIn (vertexCell (n+1)) U (refineVertex w) :=
  (supportedIn_refineVertex_iff w).mpr h

end
end Quadrisecants.LiftedSplit.Grid
