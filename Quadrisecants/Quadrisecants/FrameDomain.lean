import Quadrisecants.FrameNoCut
import Quadrisecants.FrameTrim
import Quadrisecants.FrameVisits
import Quadrisecants.FrameObstacle
import Quadrisecants.FaceInputs

/-! Apply the two planar inputs to the particular connected path obstacle. -/

namespace Quadrisecants.Face

open Set Metric

variable {S : Type*} [TopologicalSpace S] [T2Space S] {k : ℝ → S}
  {T : Set ℝ} {C : Set (ℝ × ℝ)} (F : Frame k T C)

omit [T2Space S] in
theorem Frame.domain (hc : ContinuousOn k T) {u v : ℝ}
    (hcu : F.c < u) (huv : u < v) (hvd : v < F.d)
    (htrim : ∀ t ∈ Icc F.c F.d, k t ∈ k '' Icc F.a F.b → t ∈ Ioo u v)
    (same : F.SingleFace) :
    let P := k '' Icc F.a F.b ∪ F.K
    let U := connectedComponentIn Pᶜ (k u)
    PathDomain P U ∧ k u ∉ P ∧ k v ∉ P ∧ (k '' Icc u v) \ P ⊆ U := by
  let P := k '' Icc F.a F.b ∪ F.K
  have sub : Icc u v ⊆ Ioo F.c F.d := fun _ ht => ⟨hcu.trans_le ht.1, ht.2.trans_lt hvd⟩
  have off (t) (ht : t ∈ Icc u v) (h : k t ∈ P) : t ∈ Ioo u v :=
    htrim _ (Ioo_subset_Icc_self (sub ht)) (F.meet_trim hcu hvd ⟨⟨_,ht,rfl⟩,h⟩)
  have hu := left_mem_Icc.mpr huv.le
  have hv := right_mem_Icc.mpr huv.le
  have nu : k u ∉ P := fun h => lt_irrefl u (off u hu h).1
  have nv : k v ∉ P := fun h => lt_irrefl v (off v hv h).2
  obtain ⟨m,hm⟩ := nonempty_Ioo.mpr F.ab
  have ne : k m ≠ k F.a := fun e =>
    disjoint_left.mp F.missA ⟨m,hm,e⟩ F.ea
  refine ⟨⟨F.obstacle_path hc,⟨k m,.inl ⟨m,Ioo_subset_Icc_self hm,rfl⟩,
    k F.a,.inr F.ea,ne⟩,k u,nu,rfl⟩,nu,nv,?_⟩
  rintro _ ⟨⟨t,ht,rfl⟩,hn⟩
  exact same _ (sub hu) _ (sub ht) (fun e => nu (.inl e)) (fun e => hn (.inl e))

theorem Frame.nocuts (hc : ContinuousOn k T)
    (htwo : ∀ z, {s ∈ T | k s = z}.encard ≤ 2)
    {u v : ℝ} (hcu : F.c < u) (hvd : v < F.d) :
    let P := k '' Icc F.a F.b ∪ F.K
    ∀ L ⊆ k '' Icc u v ∩ P, IsPreconnected L → IsPreconnected (P \ L) := by
  intro P L hl hL
  apply F.no_cut_set hc htwo hL
  exact fun _ h => ⟨F.meet_trim hcu hvd (hl h),
    image_mono (Icc_subset_Icc hcu.le hvd.le) (hl h).1⟩

end Quadrisecants.Face
