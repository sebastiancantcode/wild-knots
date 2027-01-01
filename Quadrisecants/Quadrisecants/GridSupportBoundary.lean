import Quadrisecants.GridSupportCells

/-! The support of a chain is the union of the cells with nonzero
coefficient. Taking boundaries does not enlarge this set. -/

namespace Quadrisecants.LiftedSplit.Grid
open Set Axis
noncomputable section

variable {A M : Type*} [AddCommGroup M] {C : A → Set Space}
    {U V : Set Space} {n : ℕ}

def chainSupport (C : A → Set Space) (w : A →₀ M) : Set Space :=
  ⋃ i ∈ w.support, C i

def SupportedIn (C : A → Set Space) (U : Set Space) (w : A →₀ M) : Prop :=
  ∀ i, w i ≠ 0 → C i ⊆ U

theorem supportedIn_iff (w : A →₀ M) :
    SupportedIn C U w ↔ chainSupport C w ⊆ U := by
  constructor
  · exact fun h => iUnion₂_subset (fun i hi => h i (Finsupp.mem_support_iff.mp hi))
  · exact fun h i hi _ hx => h (mem_iUnion₂.mpr ⟨i,Finsupp.mem_support_iff.mpr hi,hx⟩)

theorem supportedIn_self (C : A → Set Space) (w : A →₀ M) :
    SupportedIn C (chainSupport C w) w := (supportedIn_iff w).mpr Subset.rfl

theorem compact_chainSupport (hc : ∀ i, IsCompact (C i)) (w : A →₀ M) :
    IsCompact (chainSupport C w) :=
  w.support.finite_toSet.isCompact_biUnion fun i _ => hc i

theorem SupportedIn.mono {w : A →₀ M} (h : SupportedIn C U w) (sub : U ⊆ V) :
    SupportedIn C V w := fun i hi => (h i hi).trans sub

theorem SupportedIn.add {w v : A →₀ M} (h : SupportedIn C U w) (g : SupportedIn C U v) :
    SupportedIn C U (w + v) := by
  intro i ne
  by_cases hi : w i = 0
  · exact g i (by simpa [hi] using ne)
  exact h i hi

theorem SupportedIn.neg {w : A →₀ M} (h : SupportedIn C U w) : SupportedIn C U (-w) :=
  fun i hi => h i (by simpa using hi)

theorem SupportedIn.sub {w v : A →₀ M} (h : SupportedIn C U w) (g : SupportedIn C U v) :
    SupportedIn C U (w - v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem SupportedIn.zero (C : A → Set Space) (U : Set Space) :
    SupportedIn C U (0 : A →₀ M) := fun _ h => (h rfl).elim

theorem SupportedIn.vanish {w : A →₀ M} (h : SupportedIn C U w)
    {T : Set Space} (ht : ¬T ⊆ U) (i : A) (s : T ⊆ C i) : w i = 0 :=
  by_contra fun hn => ht (s.trans (h i hn))

variable (R : Type*) [Ring R] [Module R M]

theorem SupportedIn.cube_boundary {w : Cube →₀ M} (h : SupportedIn (cell n) U w) :
    SupportedIn (faceCell n) U (boundaryOver R w) := by
  intro f ne
  by_contra bad
  apply ne
  change w f.2 - w (below f) = 0
  rw [h.vanish bad _ (faceCell_cell n f),h.vanish bad _ (faceCell_below n f),sub_zero]

theorem SupportedIn.face_boundary {w : Face →₀ M} (h : SupportedIn (faceCell n) U w) :
    SupportedIn (edgeCell n) U (faceBoundaryOver R w) := by
  rintro ⟨a,p⟩ ne
  by_contra bad
  have hn : a ≠ a.next := by cases a <;> decide
  have hp : a ≠ a.prev := by cases a <;> decide
  have hnp : a.next ≠ a.prev := by cases a <;> decide
  apply ne
  rw [faceBoundaryOver_apply,h.vanish bad _ (edgeCell_face n hn p),
    h.vanish bad _ (edgeCell_face_below n hn hp hnp p),
    h.vanish bad _ (edgeCell_face n hp p),h.vanish bad _ (edgeCell_face_below n hp hn hnp.symm p)]
  simp

theorem SupportedIn.edge_boundary {w : Edge →₀ M} (h : SupportedIn (edgeCell n) U w) :
    SupportedIn (vertexCell n) U (edgeBoundaryOver R w) := by
  intro p ne
  by_contra bad
  have left (a : Axis) : w (a,p) = 0 := h.vanish bad _ (vertexCell_edge n (a,p))
  have right (a : Axis) : w (a,below (a,p)) = 0 := by
    apply h.vanish bad
    have sub := tipCell_edge n (a,below (a,p))
    rwa [tip_below] at sub
  apply ne
  simp only [edgeBoundaryOver_apply,left,right,sub_zero,add_zero]

theorem chainSupport_boundary (n : ℕ) (w : Cube →₀ M) :
    chainSupport (faceCell n) (boundaryOver R w) ⊆ chainSupport (cell n) w :=
  (supportedIn_iff _).mp ((supportedIn_self _ w).cube_boundary R)

theorem chainSupport_faceBoundary (n : ℕ) (w : Face →₀ M) :
    chainSupport (edgeCell n) (faceBoundaryOver R w) ⊆ chainSupport (faceCell n) w :=
  (supportedIn_iff _).mp ((supportedIn_self _ w).face_boundary R)

theorem chainSupport_edgeBoundary (n : ℕ) (w : Edge →₀ M) :
    chainSupport (vertexCell n) (edgeBoundaryOver R w) ⊆ chainSupport (edgeCell n) w :=
  (supportedIn_iff _).mp ((supportedIn_self _ w).edge_boundary R)

end
end Quadrisecants.LiftedSplit.Grid
