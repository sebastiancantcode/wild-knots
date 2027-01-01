import Quadrisecants.FrameDomain
import Quadrisecants.ContactEnds

/-!
# Completing a path from a single face

Contact intervals may be nondegenerate. Their endpoints lie in the
closure of the chosen face. The arc boundary hypothesis supplies the
intervening interval, and the extension hypothesis gives a disk map.
-/

namespace Quadrisecants.Face

open Set

variable {S : Type*} [TopologicalSpace S] [T2Space S]
  {P U : Set S} {k : ℝ → S} {u v : ℝ}

theorem closure_of_path (ha : ArcBoundary S) (hp : PathDomain P U)
    (hc : ContinuousOn k (Icc u v)) (hu : k u ∉ P) (hv : k v ∉ P)
    (hi : InjOn k (Icc u v ∩ k ⁻¹' P)) (ho : k '' Icc u v \ P ⊆ U)
    (hn : ∀ L ⊆ k '' Icc u v ∩ P, IsPreconnected L → IsPreconnected (P \ L)) :
    k '' Icc u v ⊆ closure U := by
  have hcl : IsClosed P := by
    obtain ⟨x,y,p,he⟩ := hp.1
    rw [← he]
    exact (isCompact_range p.continuous).isClosed
  intro z hz
  by_cases h : z ∈ P
  · obtain ⟨x,y,hux,hxy,hyv,hz',hs,hi',hx,hy⟩ := contact_ends hcl hc hu hv hi ⟨hz,h⟩
    have h₀ := closure_mono ho hx
    rcases hxy.eq_or_lt with rfl | hlt
    · rw [Icc_self,image_singleton,mem_singleton_iff] at hz'
      exact hz'.symm ▸ h₀
    · have sub := Icc_subset_Icc hux.le hyv.le
      have cn := hc.mono sub
      have hnc := hn _ (subset_inter (image_mono sub) hs)
        (isPreconnected_Icc.image k cn)
      exact ha _ _ hp k x y hlt cn hi' hs hnc h₀ (closure_mono ho hy) hz'
  · exact subset_closure (ho ⟨hz,h⟩)

variable {T : Set ℝ} {C : Set (ℝ × ℝ)} (F : Frame k T C)

theorem Frame.fill (ha : ArcBoundary S) (he : Extension S) (hc : ContinuousOn k T)
    (htwo : ∀ z, {s ∈ T | k s = z}.encard ≤ 2)
    (hcu : F.c < u) (huv : u < v) (hvd : v < F.d)
    (htrim : ∀ t ∈ Icc F.c F.d, k t ∈ k '' Icc F.a F.b → t ∈ Ioo u v)
    (same : F.SingleFace) :
    Nonempty (Separator.Filling (k '' Icc F.a F.b) (k '' Icc u v)) := by
  obtain ⟨hp,hu,hv,ho⟩ := F.domain hc hcu huv hvd htrim same
  have sub : Icc u v ⊆ Ioo F.c F.d := fun _ ht => ⟨hcu.trans_le ht.1,ht.2.trans_lt hvd⟩
  have cv := hc.mono (sub.trans (Ioo_subset_Icc_self.trans F.right))
  have ni := F.nocuts hc htwo hcu hvd
  have hi := (F.inj_right htwo).mono (inter_subset_inter sub Subset.rfl)
  have hcl := closure_of_path ha hp cv hu hv hi ho ni
  exact filling_of_closure he hp subset_union_left (F.meet_trim hcu hvd) hcl
    (fun z hz => ni _ (singleton_subset_iff.mpr hz) isPreconnected_singleton)

end Quadrisecants.Face
