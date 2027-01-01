import Quadrisecants.Local
import Quadrisecants.Secant
import Mathlib.Topology.Separation.Regular

/-!
# Secant boxes from two pieces of a curve

The center is translated to zero. The base can be a compact subset of the
parameter rectangle, with the two remote parts of the curve evaluated on
its first and second coordinates. Only the local arc excludes marked
quadrisecants. The graph constructed here records hits of the entire knot.

The main theorem `boxes_of_remote_parameters` chooses a *single* positive
height and an open neighborhood of all the angular coincidences. Every
compact disk chosen inside that neighborhood inherits the graph conclusion.
-/

noncomputable section

namespace Quadrisecants.Columns

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {T : Type*} [TopologicalSpace T]
variable {K L U : Set E} {p q : T → E} {η : ℝ}

/-- Unpack the no-four condition with the same marked sets as in the local theorem. -/
theorem no_four (h : Local.marked K = ∅) :
    ∀ Q : Set E, Q ⊆ K → Q.ncard = 4 → ¬ Collinear ℝ Q := by
  intro Q hQ hn hc
  have hm : Q ∈ Local.marked K := ⟨hQ, hn, hc⟩
  rw [h] at hm
  exact hm

/-- Angular projection from zero. -/
def direction (x : E) : E := ‖x‖⁻¹ • x

/-- A column of the secant family with its two original heights determined
by the radii of its endpoints. -/
def point (x y : E) (z : ℝ) : E := Secant.column ‖x‖ ‖y‖ x y z

theorem direction_spec {x : E} (hx : 0 < ‖x‖) :
    ‖direction x‖ = 1 ∧ ‖x‖ • direction x = x := by
  constructor
  · rw [direction, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx),
      inv_mul_cancel₀ hx.ne']
  · rw [direction, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]

theorem point_zero_iff {x y : E} {z : ℝ} (hy : 0 < ‖y‖) (h : ‖y‖ < ‖x‖)
    (hl : -1 < z) (hz : z < ‖y‖) :
    point x y z = 0 ↔ z = 0 ∧ direction x = direction y := by
  obtain ⟨h₁, e₁⟩ := direction_spec (hy.trans h)
  obtain ⟨h₂, e₂⟩ := direction_spec hy
  have he := Secant.column_zero_iff h₁ h₂ h hy hz hl
  rw [e₁, e₂, eq_comm (a := direction y)] at he
  exact he

theorem point_continuous (hp : Continuous p) (hq : Continuous q)
    (h : ∀ i, ‖q i‖ < ‖p i‖) :
    Continuous (fun v : T × ℝ => point (p v.1) (q v.1) v.2) :=
  Secant.column_continuous (hp.norm.comp continuous_fst) (hq.norm.comp continuous_fst)
    continuous_snd (hp.comp continuous_fst) (hq.comp continuous_fst) (fun v => h v.1)

/-- Only the two original hits need to belong to the local arc in advance.
The small target set places any additional hits of the full knot there. -/
theorem one_hit {x y : E} {z w : ℝ}
    (hk : Local.marked K = ∅) (hx : x ∈ K) (hy : y ∈ K) (h : ‖y‖ < ‖x‖)
    (hloc : U ∩ L ⊆ K) (hz : z < ‖y‖) (hw : w < ‖y‖)
    (h₁ : point x y z ∈ U ∩ L) (h₂ : point x y w ∈ U ∩ L) : z = w := by
  have hne : x ≠ y := fun e => h.ne (congrArg norm e.symm)
  exact Secant.height_unique (no_four hk) hx hy hne h hz hw (hloc h₁) (hloc h₂)

/-- The entire coincidence set in the chosen strict radial order. -/
def coincidences (p q : T → E) : Set T := {i | direction (p i) = direction (q i)}

theorem coincidences_closed (hp : Continuous p) (hq : Continuous q)
    (hr : ∀ i, 0 < ‖q i‖) (h : ∀ i, ‖q i‖ < ‖p i‖) :
    IsClosed (coincidences p q) := by
  have he : coincidences p q = {i | point (p i) (q i) 0 = 0} := by
    ext i
    simp [coincidences, point_zero_iff (hr i) (h i) neg_one_lt_zero (hr i)]
  rw [he]
  exact isClosed_eq (Secant.column_continuous hp.norm hq.norm continuous_const hp hq h)
    continuous_const

/-- All hits on the product of the base with the closed height interval. -/
def hits (p q : T → E) (η : ℝ) (L : Set E) : Set (T × ℝ) :=
  Secant.boxHits (fun i => ‖p i‖) (fun i => ‖q i‖) p q η L

omit [TopologicalSpace T] in
theorem mem_hits {i : T} {z : ℝ} :
    (i, z) ∈ hits p q η L ↔ z ∈ Icc (-η) η ∧ point (p i) (q i) z ∈ L :=
  ⟨fun hv => ⟨hv.1.2, hv.2⟩, fun hv => ⟨⟨mem_univ _, hv.1⟩, hv.2⟩⟩

/-- The set of hits, with no restriction on which columns have a hit. -/
def HeightGraph (S : Set (T × ℝ)) : Prop :=
  ∃ C : Set T, IsClosed C ∧ ∃ g : C → ℝ, Continuous g ∧
    S = range (fun i : C => (i.val, g i))

/-- Use the actual radii on any compact base. The no-four assumption on
`K` is sufficient even if `L` has quadrisecants outside the target. -/
theorem graph_on_base [CompactSpace T] [T2Space T]
    (hL : IsClosed L) (hk : Local.marked K = ∅) (hloc : U ∩ L ⊆ K)
    (hp : Continuous p) (hq : Continuous q) (hpK : ∀ i, p i ∈ K) (hqK : ∀ i, q i ∈ K)
    (h : ∀ i, ‖q i‖ < ‖p i‖) (hη : 0 < η) (hs : ∀ i, η < ‖q i‖)
    (hu : ∀ i z, z ∈ Icc (-η) η → point (p i) (q i) z ∈ U) :
    HeightGraph (hits p q η L) ∧
    ∃ W : Set T, IsOpen W ∧ (∀ i, (i, (0 : ℝ)) ∈ hits p q η L → i ∈ W) ∧
      ∀ i ∈ W, ∀ z, (i, z) ∈ hits p q η L → |z| < η / 2 := by
  refine Secant.box_graph_and_clearance hL (no_four hk) hp.norm hq.norm hp hq hpK hqK
    (fun i e => (h i).ne (congrArg norm e.symm)) h hη hs ?_
  exact fun i z hz hv => hloc ⟨hu i z hz, hv⟩

/-- The tube lemma supplies one height interval for a neighborhood of *all*
coincidences. The additional inequality keeps the old hits outside that interval. -/
theorem uniform_tube [CompactSpace T] (hp : Continuous p) (hq : Continuous q)
    (hr : ∀ i, 0 < ‖q i‖) (h : ∀ i, ‖q i‖ < ‖p i‖) (hU : IsOpen U) (hu : 0 ∈ U) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∃ V : Set T, IsOpen V ∧ coincidences p q ⊆ V ∧
      (∀ i ∈ V, η < ‖q i‖) ∧
      ∀ i ∈ V, ∀ z ∈ Icc (-η) η, point (p i) (q i) z ∈ U := by
  let F := fun v : T × ℝ => point (p v.1) (q v.1) v.2
  let O := F ⁻¹' U ∩ {v : T × ℝ | v.2 < ‖q v.1‖}
  have ho : IsOpen O := (hU.preimage (point_continuous hp hq h)).inter
    (isOpen_lt continuous_snd (hq.norm.comp continuous_fst))
  have sub : coincidences p q ×ˢ ({0} : Set ℝ) ⊆ O := by
    rintro ⟨i, z⟩ ⟨hi, hz⟩
    change z = 0 at hz
    subst z
    refine ⟨?_, hr i⟩
    change point (p i) (q i) 0 ∈ U
    rw [(point_zero_iff (hr i) (h i) neg_one_lt_zero (hr i)).mpr ⟨rfl, hi⟩]
    exact hu
  obtain ⟨V, W, hv, hw, hV, hW, hn⟩ := generalized_tube_lemma
    (coincidences_closed hp hq hr h).isCompact isCompact_singleton ho sub
  obtain ⟨ε, he, hball⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton 0)))
  obtain ⟨η, hη, hsmall⟩ := exists_between (lt_min he zero_lt_one)
  have inc : Icc (-η) η ⊆ W := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    exact (abs_le.mpr hz).trans_lt (lt_min_iff.mp hsmall).1
  refine ⟨η, ⟨hη, (lt_min_iff.mp hsmall).2⟩, V, hv, hV, ?_, ?_⟩
  · intro i hi
    exact (hn (show (i, η) ∈ V ×ˢ W from ⟨hi, inc ⟨neg_le_self hη.le, le_rfl⟩⟩)).2
  · intro i hi z hz
    exact (hn (show (i, z) ∈ V ×ˢ W from ⟨hi, inc hz⟩)).1

/-- These conclusions hold simultaneously for every compact subbase of `V`.
The height graph concerns the entire knot `L`, including any parts outside
the possibly much smaller arc with no marked quadrisecants. -/
structure BoxNeighborhood (p q : T → E) (L U : Set E) (V : Set T) (η : ℝ) : Prop where
  height : η ∈ Ioo (0 : ℝ) 1
  isOpen : IsOpen V
  covers : coincidences p q ⊆ V
  old_heights : ∀ i ∈ V, η < ‖q i‖ ∧ ‖q i‖ < ‖p i‖
  inside : ∀ i ∈ V, ∀ z ∈ Icc (-η) η, point (p i) (q i) z ∈ U
  one_hit : ∀ i ∈ V, ∀ z w, (i, z) ∈ hits p q η L → (i, w) ∈ hits p q η L → z = w
  clearance : ∀ i ∈ V, ∀ z, (i, z) ∈ hits p q η L → |z| < η / 2
  graph : ∀ D : Set T, IsCompact D → D ⊆ V →
    HeightGraph (hits (fun i : D => p i) (fun i : D => q i) η L)

/-- Given the ordered remote points, compactness and absence of a local
marked quadrisecant suffice for a graph with uniform clearance from both caps. -/
theorem boxes_of_marked_empty [CompactSpace T] [T2Space T]
    (hL : IsClosed L) (h0 : 0 ∈ L) (hk : Local.marked K = ∅)
    (hU : IsOpen U) (hu : 0 ∈ U) (hloc : U ∩ L ⊆ K)
    (hp : Continuous p) (hq : Continuous q) (hpK : ∀ i, p i ∈ K) (hqK : ∀ i, q i ∈ K)
    (hr : ∀ i, 0 < ‖q i‖) (h : ∀ i, ‖q i‖ < ‖p i‖) :
    ∃ V η, BoxNeighborhood p q L U V η := by
  obtain ⟨η, hη, A, hA, hzA, hsmall, hin⟩ := uniform_tube hp hq hr h hU hu
  -- First pass to a compact base around the whole angular zero set.
  obtain ⟨B, hB, hzB, hBA⟩ :=
    normal_exists_closure_subset (coincidences_closed hp hq hr h) hA hzA
  have onBase (D : Set T) (hc : IsCompact D) (hD : D ⊆ A) :
      let S := hits (fun i : D => p i) (fun i : D => q i) η L
      HeightGraph S ∧ ∃ W : Set D, IsOpen W ∧ (∀ i, (i, (0 : ℝ)) ∈ S → i ∈ W) ∧
        ∀ i ∈ W, ∀ z, (i, z) ∈ S → |z| < η / 2 := by
    let _ : CompactSpace D := isCompact_iff_compactSpace.mp hc
    exact graph_on_base hL hk hloc (hp.comp continuous_subtype_val)
      (hq.comp continuous_subtype_val) (fun i => hpK i) (fun i => hqK i) (fun i => h i)
      hη.1 (fun i => hsmall i (hD i.property)) (fun i => hin i (hD i.property))
  obtain ⟨_, W, hW, hZW, hclear⟩ := onBase (closure B) isClosed_closure.isCompact hBA
  -- Pull the relatively open set back to an open neighborhood in the original base.
  obtain ⟨W', hW', he⟩ := isOpen_induced_iff.mp hW
  have hWA : B ∩ W' ⊆ A := fun _ hi => hBA (subset_closure hi.1)
  refine ⟨B ∩ W', η, hη, hB.inter hW', ?_, fun i hi => ⟨hsmall i (hWA hi), h i⟩,
    fun i hi => hin i (hWA hi), ?_, ?_, fun D hc hd => (onBase D hc (hd.trans hWA)).1⟩
  · intro i hi
    have hBi := hzB hi
    refine ⟨hBi, ?_⟩
    let j : closure B := ⟨i, subset_closure hBi⟩
    change j ∈ (Subtype.val : closure B → T) ⁻¹' W'
    rw [he]
    apply hZW
    apply mem_hits.mpr
    refine ⟨⟨neg_nonpos.mpr hη.1.le, hη.1.le⟩, ?_⟩
    change point (p i) (q i) 0 ∈ L
    rw [(point_zero_iff (hr i) (h i) neg_one_lt_zero (hr i)).mpr ⟨rfl, hi⟩]
    exact h0
  · intro i hi z w hz hw
    obtain ⟨hz', hzl⟩ := mem_hits.mp hz
    obtain ⟨hw', hwl⟩ := mem_hits.mp hw
    have hs := hsmall i (hWA hi)
    exact one_hit hk (hpK i) (hqK i) (h i) hloc (hz'.2.trans_lt hs) (hw'.2.trans_lt hs)
      ⟨hin i (hWA hi) z hz', hzl⟩ ⟨hin i (hWA hi) w hw', hwl⟩
  · intro i hi z hz
    let j : closure B := ⟨i, subset_closure hi.1⟩
    have hj : j ∈ W := by rw [← he]; exact hi.2
    exact hclear j hj z (mem_hits.mpr (mem_hits.mp hz))

/-- A compact embedded curve, an open parameter arc `A` through the marked
point, and two remote parameter maps `s,t`. Their strictly ordered radii
are the only separation condition on the chosen compact base. For any
prescribed open target about zero the theorem constructs the smaller
neighborhood needed to keep all additional hits on `γ '' A`. -/
theorem boxes_of_remote_parameters [CompactSpace T] [T2Space T]
    {M : Type*} [TopologicalSpace M] [CompactSpace M] {γ : M → E}
    {A : Set M} {s t : T → M}
    (hc : Continuous γ) (hi : Function.Injective γ) (hA : IsOpen A) (h0 : 0 ∈ γ '' A)
    (hk : Local.marked (γ '' A) = ∅)
    (hs : Continuous s) (ht : Continuous t) (hsA : ∀ i, s i ∈ A) (htA : ∀ i, t i ∈ A)
    (hpos : ∀ i, γ (t i) ≠ 0) (horder : ∀ i, ‖γ (t i)‖ < ‖γ (s i)‖)
    (hU : IsOpen U) (hu : 0 ∈ U) :
    ∃ V η, BoxNeighborhood (γ ∘ s) (γ ∘ t) (range γ) U V η := by
  obtain ⟨a, ha, ha0⟩ := h0
  let U' := U ∩ (γ '' Aᶜ)ᶜ
  have ho : IsOpen U' := hU.inter (hA.isClosed_compl.isCompact.image hc).isClosed.isOpen_compl
  have hu' : 0 ∈ U' := by
    refine ⟨hu, ?_⟩
    rintro ⟨b, hb, hb0⟩
    exact hb ((hi (hb0.trans ha0.symm)).symm ▸ ha)
  have hloc : U' ∩ range γ ⊆ γ '' A := by
    rintro _ ⟨hx, b, rfl⟩
    exact ⟨b, Classical.byContradiction fun h => hx.2 ⟨b, h, rfl⟩, rfl⟩
  obtain ⟨V, η, hbox⟩ := boxes_of_marked_empty
    (isCompact_range hc).isClosed (show 0 ∈ range γ from ⟨a, ha0⟩) hk ho hu' hloc
    (hc.comp hs) (hc.comp ht) (fun i => ⟨s i, hsA i, rfl⟩) (fun i => ⟨t i, htA i, rfl⟩)
    (fun i => norm_pos_iff.mpr (hpos i)) horder
  exact ⟨V, η, { hbox with inside := fun i hi z hz => (hbox.inside i hi z hz).1 }⟩

end Quadrisecants.Columns
