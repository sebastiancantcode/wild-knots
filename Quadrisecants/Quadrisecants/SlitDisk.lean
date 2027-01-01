import Quadrisecants.NoRepeat
import Quadrisecants.MatchTrace
import Quadrisecants.DiskQuotient
import Quadrisecants.ReclockHalf
import Quadrisecants.ArcDomain
import Quadrisecants.ChartPlane

/-!
# Straightening a planar arc from a disk extension

Every slit has the same quotient description: two boundary arcs
are identified by matching their parameters, with no further
identifications. The chosen point at infinity is fixed.
-/

namespace Quadrisecants.Double
open Set Metric Face
local notation "I" => unitInterval
variable {X : Type*} [MetricSpace X] [CompactSpace X]
  (charts : ∀ o : X, Nonempty (({o}ᶜ : Set X) ≃ₜ ℂ))
  (h : DiskTheorem X)

include charts h in
theorem presentation {a : I → X} (ca : Continuous a) (ia : Function.Injective a)
    {o : X} (ho : o ∉ range a) :
    ∃ M : Presentation (range a), Nonempty (Sheets a M.f) := by
  obtain ⟨hp,he⟩ := arc_domain charts ca ia ho
  obtain ⟨d⟩ := disk_data charts h hp
  have bd : d.f '' sphere 0 1 = range a := by
    refine Subset.antisymm d.boundary.image_subset ?_
    intro z hz
    have all : d.f '' (ball 0 1 ∪ sphere 0 1) = univ := by
      rw [ball_union_sphere,d.covers,he]
    rw [image_union,d.interior] at all
    exact (all.symm.subset (mem_univ z)).resolve_left (fun n => n hz)
  obtain ⟨x,hx⟩ : ∃ x : S, d.f x = a 0 := by
    obtain ⟨x,b,e⟩ := bd.symm.subset (mem_range_self 0)
    exact ⟨⟨x,b⟩,e⟩
  obtain ⟨y,hy⟩ : ∃ y : S, d.f y = a 1 := by
    obtain ⟨y,b,e⟩ := bd.symm.subset (mem_range_self 1)
    exact ⟨⟨y,b⟩,e⟩
  have ne : x ≠ y := fun e => zero_ne_one (ia (hx.symm.trans (e.symm ▸ hy)))
  obtain ⟨p,q,cp,cq,ip,iq,p0,p1,q0,q1,cover,meet⟩ := two_arcs ne
  have fp := halves_inj d charts ca ia hx hy ip cq q0 q1 meet
  have fq := halves_inj d charts ca ia hx hy iq cp p0 p1 ((inter_comm _ _).trans meet)
  let f : ↥S → X := fun z => d.f z
  have cf : Continuous f := (d.cont.mono sphere_subset_closedBall).domRestrict
  obtain ⟨r,r0,r1,fr⟩ := reindex_half ca ia cp cf
    (fun t => d.boundary (p t).property) (by rw [p0]; exact hx) (by rw [p1]; exact hy) fp
  obtain ⟨s,s0,s1,fs⟩ := reindex_half ca ia cq cf
    (fun t => d.boundary (q t).property) (by rw [q0]; exact hx) (by rw [q1]; exact hy) fq
  refine ⟨⟨d.f,d.cont,d.interior,d.inj,bd⟩,⟨⟨p ∘ r,q ∘ s,cp.comp r.continuous,
    cq.comp s.continuous,ip.comp r.injective,iq.comp s.injective,?_,?_,?_,?_,fr,fs⟩⟩⟩
  · simp only [Function.comp_apply,r0,s0,p0,q0]
  · simp only [Function.comp_apply,r1,s1,p1,q1]
  · rw [r.surjective.range_comp, s.surjective.range_comp,cover]
  · rw [r.surjective.range_comp, s.surjective.range_comp,meet]
    simp only [Function.comp_apply,r0,r1,p0,p1]

include charts h in
theorem equivalent {o : X} (a b : I → X)
    (ca : Continuous a) (ia : Function.Injective a) (oa : o ∉ range a)
    (cb : Continuous b) (ib : Function.Injective b) (ob : o ∉ range b) :
    ∃ H : X ≃ₜ X, H o = o ∧ H '' range a = range b := by
  obtain ⟨M,⟨u⟩⟩ := presentation charts h ca ia oa
  obtain ⟨N,⟨v⟩⟩ := presentation charts h cb ib ob
  obtain ⟨g,hg⟩ := u.matching v ia ib
  exact presentation_equiv M N oa ob g hg

include charts h in
theorem straighten (o : X) : Slit.ArcTheorem := by
  obtain ⟨e⟩ := charts o
  exact arc_theorem e (equivalent charts h)

end Quadrisecants.Double
