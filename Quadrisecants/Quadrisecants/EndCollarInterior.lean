import Quadrisecants.EndCollarContainment
import Quadrisecants.EndCollarTucker
import Quadrisecants.ConePatchPaths

/-!
# Containment at interior points of the retained arc

Away from the cut spheres, a ball small enough to avoid the compact
test set and lie in the relative neighborhood sees precisely the
original arc. The smaller ball supplied by finite containment has
path-connected complement there.
-/

namespace Quadrisecants.EndCollar
open Set Metric Topology Trace
noncomputable section

variable {Y : Type*} [MetricSpace Y] {L J O U T C : Set Y} {p : Y}

def ChartsAt (T : Set Y) (y : Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ ball y δ ∧
    FiniteCover.Small ((Subtype.val : T → Y) ⁻¹' V) ∧
    Finite (ZerothHomotopy ↥((Subtype.val : T → Y) ⁻¹' V))

variable {E : Type*} [MetricSpace E] {j : E → Y} {x : E} {K : Set E}

theorem Retained.interior_charts (R : Retained (j '' K) L J O p U)
    (emb : IsOpenEmbedding j) (hx : j x ∈ J) (inside : j x ∈ interior L)
    (cc : IsCompact C) (cm : C ⊆ L \ J)
    (h : FiniteAt K x) (pc : ∀ r : ℝ, 0 < r → IsPathConnected (ball x r \ K)) :
    ChartsAt ((L \ J) \ C) (j x) := by
  intro δ hδ
  obtain ⟨W,opW,eW⟩ := isOpen_induced_iff.mp R.openRel
  have rel (z : Y) (hz : z ∈ L) : z ∈ W ↔ z ∈ O := by
    change (⟨z,hz⟩ : L) ∈ Subtype.val ⁻¹' W ↔ (⟨z,hz⟩ : L) ∈ Subtype.val ⁻¹' O
    rw [eW]
  let Q := ((interior L ∩ W) \ C) ∩ ball (j x) δ
  have op : IsOpen Q := ((isOpen_interior.inter opW).sdiff cc.isClosed).inter isOpen_ball
  have near : j x ∈ Q :=
    ⟨⟨⟨inside,(rel _ (interior_subset inside)).mpr (R.meets.symm.subset hx).1⟩,
       fun hc => (cm hc).2 hx⟩,mem_ball_self hδ⟩
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp (op.preimage emb.continuous) x near
  obtain ⟨r,hr,hle,inc,hinc⟩ := h ε hε
  let Z := (L \ J) \ C
  have right : j '' (ball x ε \ K) ⊆ Z := by
    rintro _ ⟨z,hz,rfl⟩
    have q : j z ∈ Q := sub hz.1
    refine ⟨⟨interior_subset q.1.1.1,fun hJ => hz.2 ?_⟩,q.1.2⟩
    exact (emb.injective.mem_set_image.mp (R.meets.symm.subset hJ).2)
  have small : ball x r ⊆ ball x ε := ball_subset_ball hle
  have eq : Z ∩ j '' ball x r = j '' (ball x r \ K) := by
    ext y
    constructor
    · rintro ⟨hy,z,hz,rfl⟩
      have q : j z ∈ Q := sub (small hz)
      exact ⟨z,⟨hz,fun hk => hy.1.2 (R.meets.subset
        ⟨(rel _ hy.1.1).mp q.1.1.2,mem_image_of_mem j hk⟩)⟩,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨right (mem_image_of_mem j (inc hz)),mem_image_of_mem j hz.1⟩
  refine ⟨j '' ball x r,emb.isOpenMap _ isOpen_ball,mem_image_of_mem j (mem_ball_self hr),
    ?_,hinc.small_in emb.isEmbedding eq.subset right,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact (show j z ∈ Q from sub (small hz)).2
  have path : IsPathConnected ((Subtype.val : Z → Y) ⁻¹' (j '' ball x r)) := by
    apply IsEmbedding.subtypeVal.toIsInducing.isPathConnected_iff.mpr
    rw [Subtype.image_preimage_coe,eq]
    exact (pc r hr).image emb.continuous
  let _ := isPathConnected_iff_pathConnectedSpace.mp path
  infer_instance

/-- The two remaining chart calculations are at the cut points and
away from the retained arc. -/
theorem Retained.end_charts (R : Retained (j '' K) L J O p U)
    (emb : IsOpenEmbedding j) (h : ∀ x ∈ K, FiniteAt K x)
    (pc : ∀ x ∈ K, ∀ r : ℝ, 0 < r → IsPathConnected (ball x r \ K))
    {test : Set Y → Prop}
    (charts : ∀ C ⊆ L \ J, IsCompact C → test C →
      LocallyPathConnectedSpace ↥((L \ J) \ C) ∧
      (∀ y ∈ L \ J, ChartsAt ((L \ J) \ C) y) ∧
      (∀ y ∈ J \ interior L, ChartsAt ((L \ J) \ C) y)) :
    EndCharts L (L \ J) test := by
  intro C cm cc tc
  obtain ⟨loc,outside,cuts⟩ := charts C cm cc tc
  have all (y : Y) (hy : y ∈ L) : ChartsAt ((L \ J) \ C) y := by
    by_cases hj : y ∈ J
    · by_cases hi : y ∈ interior L
      · obtain ⟨x,hx,rfl⟩ := (R.meets.symm.subset hj).2
        exact R.interior_charts emb hj hi cc cm (h x hx) (pc x hx)
      exact cuts y ⟨hj,hi⟩
    exact outside y ⟨hy,hj⟩
  refine ⟨loc,?_,?_⟩
  · intro y hy
    obtain ⟨V,op,mem,_,s,_⟩ := all y hy 1 zero_lt_one
    exact ⟨V,op,mem,s⟩
  · intro y hy ε he
    obtain ⟨W,op,mem,sub,_,fin⟩ := all y hy ε he
    exact ⟨W,op,mem,sub,fin⟩

end
end Quadrisecants.EndCollar
