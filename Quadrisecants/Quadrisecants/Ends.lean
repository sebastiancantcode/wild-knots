import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Homotopy.Basic

/-!
# Localizing a component of the exterior near a point of the wild set

In §7.3 of the wild-knot argument there are two compact sets. The first
depends only on the target neighborhood and the exterior. The second may
be chosen later, after constructing a collar neighborhood of infinity.
The small source ball must be allowed to depend on this second choice.
-/

namespace Quadrisecants.Ends

open Set
open scoped Topology

section Topological

variable {X : Type*} [TopologicalSpace X] {W M T : Set X} {p : X}

/-- Removing an open cover of the possible new limit points of `M` leaves
a compact subset of `M`. The ambient space in the application is `S³`. -/
theorem compact_remainder (hc : IsCompact (closure M)) (hm : closure M ⊆ M ∪ W)
    {G : Set X} (ho : IsOpen G) (hw : W ⊆ G) : IsCompact (M \ G) := by
  have he : M \ G = closure M \ G := by
    refine Subset.antisymm (fun _ h => ⟨subset_closure h.1, h.2⟩) ?_
    intro x hx
    exact ⟨(hm hx.1).resolve_right (fun hxw => hx.2 (hw hxw)), hx.2⟩
  rw [he]
  exact hc.diff ho

variable [T2Space X]

/-- A clopen neighborhood in the subspace `W` and disjoint *ambient*
open neighborhoods of both pieces. The first stays inside the target. -/
theorem separate_clopen (hw : IsCompact W) (htd : IsTotallyDisconnected W)
    (hp : p ∈ W) (ht : T ∈ 𝓝 p) :
    ∃ A : Set W, IsClopen A ∧ (⟨p, hp⟩ : W) ∈ A ∧
      ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ U ⊆ T ∧
        Subtype.val '' A ⊆ U ∧ Subtype.val '' Aᶜ ⊆ V := by
  let : CompactSpace W := isCompact_iff_compactSpace.mp hw
  let : TotallyDisconnectedSpace W := totallyDisconnectedSpace_subtype_iff.mpr htd
  obtain ⟨O, hOT, hO, hpO⟩ := mem_nhds_iff.mp ht
  have hp' : (⟨p, hp⟩ : W) ∈ (Subtype.val : W → X) ⁻¹' O := hpO
  obtain ⟨A, hA, hpA, hAO⟩ :=
    exists_isClopen_mem_of_isOpen (hO.preimage continuous_subtype_val) hp'
  have hd : Disjoint (Subtype.val '' A) (Subtype.val '' Aᶜ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    have hba : b = a := Subtype.ext he
    exact hb (hba.symm ▸ ha)
  obtain ⟨U, V, hU, hV, hAU, hAV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    (hA.isClosed.isCompact.image continuous_subtype_val)
    (hA.compl.isClosed.isCompact.image continuous_subtype_val) hd
  refine ⟨A, hA, hpA, U ∩ O, V, hU.inter hO, hV, hUV.mono_left inter_subset_left,
    inter_subset_right.trans hOT, ?_, hAV⟩
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨hAU (mem_image_of_mem _ ha), hAO ha⟩

variable [CompactSpace X]

/-- The cut `M \ (U ∪ V)` is compact. A connected set outside it cannot
pass from the side of `p` to the other side, even if the set is large. -/
theorem localization_cut (hw : IsCompact W) (htd : IsTotallyDisconnected W)
    (hp : p ∈ W) (ht : T ∈ 𝓝 p) (hm : closure M ⊆ M ∪ W) :
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ p ∈ U ∧ U ⊆ T ∧
      W ⊆ U ∪ V ∧ IsCompact (M \ (U ∪ V)) ∧
      ∀ C : Set X, IsPreconnected C → C ⊆ M → Disjoint C (M \ (U ∪ V)) →
        (C ∩ U).Nonempty → C ⊆ U := by
  obtain ⟨A, _, hpA, U, V, hU, hV, hd, hUT, hAU, hAV⟩ :=
    separate_clopen hw htd hp ht
  have hcover : W ⊆ U ∪ V := by
    intro x hx
    by_cases ha : (⟨x, hx⟩ : W) ∈ A
    · exact Or.inl (hAU ⟨⟨x, hx⟩, ha, rfl⟩)
    · exact Or.inr (hAV ⟨⟨x, hx⟩, ha, rfl⟩)
  refine ⟨U, V, hU, hV, hd, hAU ⟨⟨p, hp⟩, hpA, rfl⟩, hUT, hcover,
    compact_remainder isClosed_closure.isCompact hm (hU.union hV) hcover, ?_⟩
  intro C hC hCM hmiss hmeet
  refine hC.subset_left_of_subset_union hU hV hd ?_ hmeet
  intro x hx
  by_contra h
  exact Set.disjoint_left.mp hmiss hx ⟨hCM hx, h⟩

/-- The first compact set `D₀` works uniformly for all later enlargements
`D` in the exterior. Only the smaller neighborhood `G` depends on `D`. -/
theorem localize_away_from_compact (hw : IsCompact W) (htd : IsTotallyDisconnected W)
    (hp : p ∈ W) (ht : T ∈ 𝓝 p) (hm : closure M ⊆ M ∪ W) (hpM : p ∉ M) :
    ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ⊆ T ∧
      ∃ D₀ : Set X, IsCompact D₀ ∧ D₀ ⊆ M ∧
        ∀ D : Set X, IsCompact D → D₀ ⊆ D → D ⊆ M →
          ∃ G : Set X, IsOpen G ∧ p ∈ G ∧ G ⊆ U ∧ Disjoint G D ∧
            ∀ C : Set X, IsPreconnected C → C ⊆ M \ D → (C ∩ G).Nonempty → C ⊆ U := by
  obtain ⟨U, V, hU, _, _, hpU, hUT, _, hc, hlocal⟩ :=
    localization_cut hw htd hp ht hm
  refine ⟨U, hU, hpU, hUT, M \ (U ∪ V), hc, sdiff_subset, ?_⟩
  intro D hD hsub hDM
  refine ⟨U \ D, hU.sdiff hD.isClosed, ⟨hpU, fun h => hpM (hDM h)⟩, sdiff_subset,
    disjoint_sdiff_left, ?_⟩
  rintro C hC hCM ⟨x, hx, hxU, _⟩
  exact hlocal C hC (hCM.trans sdiff_subset)
    (Set.disjoint_left.mpr (fun _ hy hyD => (hCM hy).2 (hsub hyD))) ⟨x, hx, hxU⟩

end Topological

section Deformation

open unitInterval

/-- Restrict a deformation of `Z` to a smaller source `A` and target
`T ∩ Z`. Its terminal map factors continuously through `B`. -/
theorem factor_inclusion {X : Type*} [TopologicalSpace X] {Z A B T : Set X}
    {r : C(Z, Z)} (H : (ContinuousMap.id Z).Homotopy r)
    (ha : A ⊆ Z) (ha' : A ⊆ T ∩ Z) (hb : B ⊆ T ∩ Z)
    (hstay : ∀ (t : I) (x : A), (H (t, inclusion ha x) : X) ∈ T)
    (hend : ∀ x : A, (r (inclusion ha x) : X) ∈ B) :
    ∃ g : C(A, B), (∀ x, (g x : X) = (r (inclusion ha x) : X)) ∧
      ContinuousMap.Homotopic (ContinuousMap.inclusion ha')
        ((ContinuousMap.inclusion hb).comp g) := by
  let g : C(A, B) :=
    ⟨fun x => ⟨_, hend x⟩,
      (continuous_subtype_val.comp (r.continuous.comp (continuous_inclusion ha))).subtype_mk _⟩
  have hcont : Continuous (fun u : I × A => (H (u.1, inclusion ha u.2) : X)) :=
    continuous_subtype_val.comp (H.continuous.comp
      (continuous_fst.prodMk ((continuous_inclusion ha).comp continuous_snd)))
  refine ⟨g, fun _ => rfl, ⟨{
    toFun := fun u => ⟨H (u.1, inclusion ha u.2), hstay u.1 u.2, (H (u.1, inclusion ha u.2)).property⟩
    continuous_toFun := hcont.subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    exact Subtype.ext (congrArg (Subtype.val : Z → X) (H.apply_zero (inclusion ha x)))
  · intro x
    exact Subtype.ext (congrArg (Subtype.val : Z → X) (H.apply_one (inclusion ha x)))

open Metric

variable {X : Type*} [MetricSpace X] {W M T Z : Set X} {p : X}

/-- The shrinking condition on a disk fiber in §7.1 gives the displacement
estimate at every point of the fiber throughout a fiberwise motion. -/
theorem fiber_displacement {F : Set X} {c x y : X} (hf : IsCompact F)
    (hc : c ∈ F) (hx : x ∈ F) (hy : y ∈ F)
    (hsmall : diam F ≤ infDist c W / 2) :
    dist y x ≤ infDist x W := by
  have h : dist y x + dist c x ≤ infDist x W + dist c x := calc
    _ ≤ diam F + diam F := add_le_add (dist_le_diam_of_mem hf.isBounded hy hx)
      (dist_le_diam_of_mem hf.isBounded hc hx)
    _ ≤ infDist c W / 2 + infDist c W / 2 := add_le_add hsmall hsmall
    _ = infDist c W := add_halves _
    _ ≤ _ := infDist_le_infDist_add_dist
  exact le_of_add_le_add_right h

/-- One radius works at every time of the deformation, even though the
maps are only defined on `Z` and the point `p` may lie outside `Z`. -/
theorem controlled_ball {r : C(Z, Z)} (H : (ContinuousMap.id Z).Homotopy r)
    (hmove : ∀ (t : I) (x : Z), dist (H (t, x) : X) x ≤ infDist (x : X) W)
    (hp : p ∈ W) (ht : T ∈ 𝓝 p) :
    ∃ δ > 0, ball p δ ⊆ T ∧
      ∀ (t : I) (x : Z), (x : X) ∈ ball p δ → (H (t, x) : X) ∈ T := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨ε / 2, half_pos hε, (ball_subset_ball (half_lt_self hε).le).trans hball, ?_⟩
  intro t x hx
  have hx' := Metric.mem_ball.mp hx
  apply hball
  rw [Metric.mem_ball]
  calc
    _ ≤ dist (H (t, x) : X) x + dist (x : X) p := dist_triangle _ _ _
    _ ≤ dist (x : X) p + dist (x : X) p :=
      add_le_add ((hmove t x).trans (infDist_le_dist_of_mem hp)) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hx' hx'
    _ = ε := add_halves _

variable [CompactSpace X]

/-- For the knot complement `Z` and a deformation into the exterior `M`,
choose the compact cut before choosing the collar `E`. The compact `D`
can be the complement of the relative interior of `E`. Every sufficiently
small connected `A` in `Z`, in particular a connected ball complement,
then has inclusion into `T ∩ Z` homotopic to a map through a single
component of `E` lying entirely in the target. -/
theorem localize_deformation (hw : IsCompact W) (htd : IsTotallyDisconnected W)
    (hp : p ∈ W) (ht : T ∈ 𝓝 p) (hm : closure M ⊆ M ∪ W) (hpM : p ∉ M)
    (hMZ : M ⊆ Z) {r : C(Z, Z)} (H : (ContinuousMap.id Z).Homotopy r)
    (hr : ∀ x, (r x : X) ∈ M)
    (hmove : ∀ (t : I) (x : Z), dist (H (t, x) : X) x ≤ infDist (x : X) W) :
    ∃ D₀ : Set X, IsCompact D₀ ∧ D₀ ⊆ M ∧
      ∀ E D : Set X, E ⊆ M → Disjoint E D₀ → IsCompact D → D ⊆ M → M \ D ⊆ E →
        ∃ δ > 0, ball p δ ⊆ T ∧
          ∀ A : Set X, IsConnected A → A ⊆ ball p δ → ∀ ha : A ⊆ Z,
            ∃ y ∈ E, ∃ ha' : A ⊆ T ∩ Z, ∃ hb : connectedComponentIn E y ⊆ T ∩ Z,
              ∃ g : C(A, connectedComponentIn E y),
                (∀ x, (g x : X) = (r (inclusion ha x) : X)) ∧
                ContinuousMap.Homotopic (ContinuousMap.inclusion ha')
                  ((ContinuousMap.inclusion hb).comp g) := by
  obtain ⟨U, V, hU, _, _, hpU, hUT, _, hc, hlocal⟩ :=
    localization_cut hw htd hp ht hm
  refine ⟨M \ (U ∪ V), hc, sdiff_subset, ?_⟩
  intro E D hEM hmiss hD hDM htail
  have hu : U \ D ∈ 𝓝 p :=
    (hU.sdiff hD.isClosed).mem_nhds ⟨hpU, fun h => hpM (hDM h)⟩
  obtain ⟨δ, hδ, hball, hstay⟩ := controlled_ball H hmove hp hu
  have hbt : ball p δ ⊆ T := hball.trans (sdiff_subset.trans hUT)
  refine ⟨δ, hδ, hbt, ?_⟩
  intro A hA hsmall ha
  let : ConnectedSpace A := isConnected_iff_connectedSpace.mp hA
  let f : A → X := fun x => (r (inclusion ha x) : X)
  have hf : Continuous f :=
    continuous_subtype_val.comp (r.continuous.comp (continuous_inclusion ha))
  have hend (x : A) : f x ∈ U \ D := by
    have h := hstay 1 (inclusion ha x) (hsmall x.property)
    rw [H.apply_one] at h
    exact h
  have hE : range f ⊆ E := by
    rintro _ ⟨x, rfl⟩
    exact htail ⟨hr (inclusion ha x), (hend x).2⟩
  obtain ⟨y, hy⟩ := (isConnected_range hf).nonempty
  have hcomp := (isConnected_range hf).isPreconnected.subset_connectedComponentIn hy hE
  have hcompE := connectedComponentIn_subset E y
  have hyU : y ∈ U := by
    obtain ⟨x, rfl⟩ := hy
    exact (hend x).1
  have hcompU := hlocal _ isPreconnected_connectedComponentIn (hcompE.trans hEM)
    (hmiss.mono_left hcompE) ⟨y, hcomp hy, hyU⟩
  refine ⟨y, hE hy, subset_inter (hsmall.trans hbt) ha,
    subset_inter (hcompU.trans hUT) (hcompE.trans (hEM.trans hMZ)), ?_⟩
  exact factor_inclusion H ha _ _
    (fun t x => hUT (hstay t (inclusion ha x) (hsmall x.property)).1)
    (fun x => hcomp (mem_range_self x))

end Deformation

end Quadrisecants.Ends
