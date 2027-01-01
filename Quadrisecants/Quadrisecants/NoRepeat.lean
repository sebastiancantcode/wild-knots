import Quadrisecants.Reconnect
import Quadrisecants.ArcSector
import Quadrisecants.DoubleCircle

/-!
# No repetitions on one bank of a slit

A chord with equal endpoint images would separate the disk. The other
bank stays in a single sector and joins both ends of the slit in its
closure. This reconnects the slit after deleting the double value.
-/

namespace Quadrisecants.Double
open Set Metric Face
local notation "I" => unitInterval
variable {X : Type*} [MetricSpace X] {a : I → X}
  (d : DiskData (range a) (range a)ᶜ)

theorem disk_off : Disjoint (d.f '' ball 0 1) (range a) := by
  rw [d.interior]
  exact disjoint_left.mpr fun _ h => h

theorem sector_disjoint {x y : ℂ} (hx : x ∈ sphere 0 1) (hy : y ∈ sphere 0 1)
    {C : Set ℂ} (sub : C ⊆ ball 0 1 \ segment ℝ x y) :
    Disjoint (d.f '' C) (d.f '' segment ℝ x y) := by
  apply disjoint_left.mpr
  rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
  by_cases b : t ∈ ball 0 1
  · exact (sub hs).2 (d.inj b (sub hs).1 e ▸ ht)
  have hcl := (convex_closedBall _ _).segment_subset
    (sphere_subset_closedBall hx) (sphere_subset_closedBall hy) ht
  have he : t ∈ sphere 0 1 := mem_sphere.mpr
    (le_antisymm (mem_closedBall.mp hcl) (not_lt.mp (mt mem_ball.mpr b)))
  exact disjoint_left.mp (disk_off d) ⟨s,(sub hs).1,e.symm⟩ (d.boundary he)

variable [CompactSpace X]

theorem halves_inj (charts : ∀ o : X, Nonempty (({o}ᶜ : Set X) ≃ₜ ℂ))
    (ca : Continuous a) (ia : Function.Injective a)
    {x y : S} (hx : d.f x = a 0) (hy : d.f y = a 1)
    {p q : I → ↥S} (ip : Function.Injective p) (cq : Continuous q)
    (q0 : q 0 = x) (q1 : q 1 = y) (meet : range p ∩ range q = {x,y}) :
    Function.Injective (fun t => d.f (p t)) := by
  intro s t eq
  change d.f (p s) = d.f (p t) at eq
  apply ip
  apply Subtype.ext
  by_contra ne
  obtain ⟨r,hr⟩ := d.boundary (p s).property
  have dis : Disjoint (range a)ᶜ (range a) := disjoint_left.mpr fun _ h => h
  have interior : 0 < r ∧ r < 1 := by
    have cut (hn : IsPreconnected (range a \ {a r})) : False :=
      ne (d.unique charts dis (mem_range_self r) hn
        ⟨sphere_subset_closedBall (p s).property,hr.symm⟩
        ⟨sphere_subset_closedBall (p t).property,(hr.trans eq).symm⟩)
    constructor
    · exact lt_of_le_of_ne (show (0:I) ≤ r from r.property.1)
        (fun e => cut (e ▸ tail_zero ca ia))
    · exact lt_of_le_of_ne (show r ≤ (1:I) from r.property.2)
        (fun e => cut (e.symm ▸ tail_one ca ia))
  let g : I → ℂ := fun u => (q u : ℂ)
  have cg : Continuous g := continuous_subtype_val.comp cq
  have out (u : I) (hu : a r = d.f (p u)) : (p u : ℂ) ∉ range g := by
    rintro ⟨v,hv⟩
    have m := meet.subset (show p u ∈ range p ∩ range q from
      ⟨mem_range_self u, v, Subtype.ext hv⟩)
    rcases m with m | m
    · rw [show p u = x from m,hx] at hu
      exact interior.1.ne' (ia hu)
    · rw [show p u = y from m,hy] at hu
      exact interior.2.ne (ia hu)
  obtain ⟨C,hc,sub,cl⟩ := arc_sector (p s).property (p t).property ne
    (isCompact_range cg) (isPreconnected_range cg)
    (range_subset_iff.mpr fun u => (q u).property) (out s hr) (out t (hr.trans eq))
  have sc : C ⊆ closedBall (0:ℂ) 1 := fun _ hz => ball_subset_closedBall (sub hz).1
  have im := (d.cont.mono (closure_minimal sc isClosed_closedBall)).image_closure
  have e0 : d.f (g 0) = a 0 := by simp only [g,q0,hx]
  have e1 : d.f (g 1) = a 1 := by simp only [g,q1,hy]
  have hn : IsPreconnected ((range a \ {d.f (p s)}) ∪ d.f '' C) := by
    rw [← hr]
    exact reconnect ca ia (hc.image d.f (d.cont.mono sc))
      (im ⟨_,cl (mem_range_self 0),e0⟩) (im ⟨_,cl (mem_range_self 1),e1⟩)
      interior.1 interior.2
  exact ne (Jordan.joined_fiber charts d.cont d.inj (d.opened _ Subset.rfl isOpen_ball)
    d.boundary (disk_off d) d.light (p s).property (p t).property eq
    (sector_disjoint d (p s).property (p t).property sub) hn)

end Quadrisecants.Double
