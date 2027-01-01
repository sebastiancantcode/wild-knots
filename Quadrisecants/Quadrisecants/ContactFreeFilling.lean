import Quadrisecants.ContactFreeDisk

/-! Replacing finitely many disjoint closed disks by their centers.
At each step the old region and the new punctured disk intersect in
the annulus where the inclusion induces an isomorphism. -/

namespace Quadrisecants.BoundaryGrid.Stage
open Set Metric ContactFree VanKampen
noncomputable section
universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S]
  {K W : Set S} (D : Stage K)

def cores (F : Finset D.ι) := ⋃ i ∈ F, (D.disk i).core
def centers (F : Finset D.ι) := (fun i => (D.disk i).center) '' (F : Set D.ι)

omit [T2Space S] in
theorem centers_cores (F : Finset D.ι) : D.centers F ⊆ D.cores F := by
  rintro _ ⟨i,hi,rfl⟩
  exact mem_iUnion₂.mpr ⟨i,hi,(D.disk i).center_core⟩

theorem open_remove (o : IsOpen W) (F : Finset D.ι) : IsOpen (W \ D.cores F) :=
  o.sdiff (F.finite_toSet.isClosed_biUnion fun i _ => (D.disk i).compact_core.isClosed)

theorem connected_remove [LocallyPathConnectedSpace S]
    (o : IsOpen W) (c : IsPathConnected W) (F : Finset D.ι)
    (sub : ∀ i ∈ F, (D.disk i).outer ⊆ W) :
    IsPathConnected (W \ D.cores F) := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa [cores] using c
  | @insert i F hi ih =>
    have sub' : ∀ j ∈ F, (D.disk j).outer ⊆ W := fun j hj =>
      sub j (Finset.mem_insert_of_mem hj)
    have inc : (D.disk i).patch ⊆ W \ D.cores F := by
      intro x hx
      have hxo := (D.disk i).patch_outer hx
      refine ⟨sub _ (Finset.mem_insert_self ..) hxo,?_⟩
      intro h
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
      exact disjoint_left.mp (D.disjoint (show i ≠ j from fun e => hi (e.symm ▸ hj)))
        hxo ((D.disk j).core_outer hxj)
    have cov : W \ D.cores F ⊆ (D.disk i).patch ∪ (D.disk i).coreᶜ :=
      fun _ _ => or_iff_not_imp_left.mpr fun h hx => h ((D.disk i).core_patch hx)
    have h := Family.BoxBoundary.outside_connected (D.disk i).open_patch
      (D.disk i).compact_core.isClosed.isOpen_compl (D.open_remove o F) inc cov
      (ih sub') (D.disk i).annulus
    have e : W \ D.cores (insert i F) = (W \ D.cores F) ∩ (D.disk i).coreᶜ := by
      ext
      simp [cores, and_comm, and_left_comm]
    rwa [e]

def fill (W : Set S) (F J : Finset D.ι) :=
  (W \ D.cores F) ∪ ⋃ i ∈ J, (D.disk i).patch \ {(D.disk i).center}

theorem open_fill (o : IsOpen W) (F J : Finset D.ι) :
    IsOpen (D.fill W F J) :=
  (D.open_remove o F).union (isOpen_iUnion fun i => isOpen_iUnion fun _ =>
    (D.disk i).open_patch.sdiff isClosed_singleton)

omit [T2Space S] in
theorem fill_finish (F : Finset D.ι) (sub : ∀ i ∈ F, (D.disk i).outer ⊆ W) :
    D.fill W F F = W \ D.centers F := by
  ext x
  constructor
  · rintro (hx|hx)
    · exact ⟨hx.1,fun h => hx.2 (D.centers_cores F h)⟩
    · obtain ⟨i,hi,hxi,ne⟩ := mem_iUnion₂.mp hx
      have ho := (D.disk i).patch_outer hxi
      refine ⟨sub _ hi ho,?_⟩
      rintro ⟨j,hj,rfl⟩
      by_cases e : i = j
      · subst j
        exact ne rfl
      exact disjoint_left.mp (D.disjoint e) ho ((D.disk j).core_outer (D.disk j).center_core)
  · rintro ⟨hx,hn⟩
    by_cases h : x ∈ D.cores F
    · obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp h
      refine Or.inr (mem_iUnion₂.mpr ⟨i,hi,(D.disk i).core_patch hxi,?_⟩)
      exact fun e => hn ⟨i,hi,(show x = (D.disk i).center from e).symm⟩
    exact Or.inl ⟨hx,h⟩

omit [T2Space S] in
theorem fill_meet (F J : Finset D.ι) (sub : ∀ i ∈ F, (D.disk i).outer ⊆ W)
    {i : D.ι} (hi : i ∈ F) (hj : i ∉ J) :
    D.fill W F J ∩ (D.disk i).patch = (D.disk i).patch ∩ (D.disk i).coreᶜ := by
  ext x
  constructor
  · rintro ⟨hx,hp⟩
    rcases hx with hx|hx
    · exact ⟨hp, fun h => hx.2 (mem_iUnion₂.mpr ⟨i,hi,h⟩)⟩
    obtain ⟨j,hj',hxj,_⟩ := mem_iUnion₂.mp hx
    exact (disjoint_left.mp (D.disjoint (show i ≠ j from fun e => hj (e.symm ▸ hj')))
      ((D.disk i).patch_outer hp) ((D.disk j).patch_outer hxj)).elim
  · rintro ⟨hp,hn⟩
    have ho := (D.disk i).patch_outer hp
    refine ⟨Or.inl ⟨sub _ hi ho,?_⟩,hp⟩
    intro hx
    obtain ⟨j,_,hxj⟩ := mem_iUnion₂.mp hx
    by_cases e : i = j
    · subst j
      exact hn hxj
    exact disjoint_left.mp (D.disjoint e) ho ((D.disk j).core_outer hxj)

omit [T2Space S] in
private theorem attach (d : Disk S) {A : Set S} (op : IsOpen A) (cp : IsPathConnected A)
    (e : A ∩ d.patch = d.patch ∩ d.coreᶜ) :
    IsPathConnected (A ∪ (d.patch \ {d.center})) ∧
      SameLoops (show A ⊆ A ∪ (d.patch \ {d.center}) from subset_union_left) := by
  have right : (A ∪ (d.patch \ {d.center})) ∩ d.patch = d.patch \ {d.center} := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      rcases h with h | h
      · have hh := e.subset ⟨h,hx⟩
        exact ⟨hx,fun eq => hh.2 ((show x = d.center from eq).symm ▸ d.center_core)⟩
      exact h
    · intro hx
      exact ⟨.inr hx,hx.1⟩
  have meet : IsPathConnected (A ∩ d.patch) := e.symm ▸ d.annulus
  have C : CollarCover A d.patch (A ∪ (d.patch \ {d.center})) :=
    ⟨op,d.open_patch,subset_union_left,union_subset_union Subset.rfl sdiff_subset,
     cp,right.symm ▸ d.punctured_connected,meet⟩
  have step : ∀ s : A ∩ d.patch ⊆ (A ∪ (d.patch \ {d.center})) ∩ d.patch,
      SameLoops s := by
    rw [e,right]
    exact d.punctured_loops
  refine ⟨cp.union d.punctured_connected ?_,SameLoops.collar C _ (step
    (fun _ hx => ⟨Or.inl hx.1,hx.2⟩))⟩
  obtain ⟨x,hx,hp⟩ := meet.nonempty
  exact ⟨x,hx,right.subset ⟨Or.inl hx,hp⟩⟩

theorem fill_loops [LocallyPathConnectedSpace S]
    (o : IsOpen W) (c : IsPathConnected W) (F : Finset D.ι)
    (sub : ∀ i ∈ F, (D.disk i).outer ⊆ W) :
    ∀ s : W \ D.cores F ⊆ W \ D.centers F, SameLoops s := by
  classical
  let A := W \ D.cores F
  have all (J : Finset D.ι) (hj : J ⊆ F) : IsPathConnected (D.fill W F J) ∧
      ∀ s : A ⊆ D.fill W F J, SameLoops s := by
    induction J using Finset.induction_on with
    | empty =>
      rw [show D.fill W F ∅ = A by simp [fill,A]]
      exact ⟨D.connected_remove o c F sub,fun _ => SameLoops.refl _⟩
    | @insert i J hi ih =>
      obtain ⟨pc,loops⟩ := ih (fun _ h => hj (Finset.mem_insert_of_mem h))
      have e := D.fill_meet F J sub (hj (Finset.mem_insert_self ..)) hi
      obtain ⟨cn,bj⟩ := attach (D.disk i) (D.open_fill o F J) pc e
      have eq : D.fill W F (insert i J) =
          D.fill W F J ∪ ((D.disk i).patch \ {(D.disk i).center}) := by
        simp [fill,union_comm,union_left_comm]
      rw [eq]
      exact ⟨cn,fun _ => (loops subset_union_left).trans bj⟩
  rw [← D.fill_finish F sub]
  exact (all F Subset.rfl).2

end
end Quadrisecants.BoundaryGrid.Stage
