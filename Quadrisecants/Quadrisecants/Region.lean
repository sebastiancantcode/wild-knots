import Quadrisecants.CircleArc
import Quadrisecants.MissingPoint
import Quadrisecants.ContactInfo
import Quadrisecants.SphereLift
import Quadrisecants.ContactChart
import Quadrisecants.EmbeddedDisk
import Quadrisecants.OrientedBoundary
import Quadrisecants.Reindex

/-!
# From a separating disk to an oriented contact chart

One embedded disk works for the entire compact intersection of the two
visits. The circle has a point outside that intersection, and a point
of the intersection is approached from the exterior. Thus the planar
arc theorem suffices for the choice of a chart and its orientation.
-/

namespace Quadrisecants.Separator

open Set Metric Realize Matching

variable {X : Type*} [TopologicalSpace X]

/-- The first visit avoids the open disk. Its contacts with the closed disk
are exactly its contacts with the second visit. -/
structure Region (U V : Set X) where
  g : ℂ → X
  cont : ContinuousOn g (closedBall 0 1)
  inj : InjOn g (closedBall 0 1)
  opened : IsOpen (g '' ball 0 1)
  sub : V ⊆ g '' closedBall 0 1
  contacts : U ∩ g '' closedBall 0 1 = U ∩ V
  inside : V \ U ⊆ g '' ball 0 1
  outside : Disjoint (g '' ball 0 1) U

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {k : ℝ → sphere (0:E) 1} {A B : Set ℝ}

theorem region_chart (hd : Module.finrank ℝ E = 3) (hs : Slit.ArcTheorem)
    (hc : ContinuousOn k A) (hc' : ContinuousOn k B)
    (ha : IsCompact A) (hb : IsCompact B) (hp : IsPreconnected A)
    (hne : (k '' A ∩ k '' B).Nonempty)
    (hq : k '' A ∩ k '' B ⊆ k '' interior A ∩ k '' interior B)
    (hi : InjOn k (A ∩ k ⁻¹' (k '' A ∩ k '' B)))
    (d : Region (k '' A) (k '' B)) :
    ∃ φ : Coord → Coord → sphere (0:E) 1,
      Cone.Chart (fun x y => (φ x y : E)) ∧
      (∀ z ∈ k '' A ∩ k '' B, ∃ x : Coord, |(x:ℝ)| < 1 ∧ φ x Sided.zero = z) ∧
      (∀ x y, φ x y ∈ d.g '' sphere 0 1 ↔ y = Sided.zero) ∧
      ∀ x y, φ x y ∈ d.g '' closedBall 0 1 ↔ (y:ℝ) ≤ 0 := by
  have hQ := (ha.image_of_continuousOn hc).inter (hb.image_of_continuousOn hc')
  have h₁ := d.cont.mono sphere_subset_closedBall
  have h₂ := d.inj.mono sphere_subset_closedBall
  obtain ⟨hclosed,hL,hopen,hdense,he⟩ := disk_facts d.cont d.inj d.opened
  have hsub : k '' A ∩ k '' B ⊆ d.g '' sphere 0 1 := by
    intro z hz
    by_contra hn
    exact disjoint_left.mp d.outside (he.subset ⟨d.sub hz.2,hn⟩) hz.1
  have hm := missing_point k ha hc hQ inter_subset_left hi d.g h₁ h₂
  obtain ⟨a,u,v,F,hu,ca,ia,hf,_,hsub',hdis,eq⟩ := circle_arc d.g h₁ h₂ hQ hsub hm
  obtain ⟨z,hz⟩ := hne
  obtain ⟨t,ht,_⟩ := hz.1
  obtain ⟨x,hx,hn⟩ := visit_outside_contacts k ha ⟨t,ht⟩ hq hi
  have ext := contact_exterior hclosed (hp.image k hc) d.contacts ⟨z,hz⟩
    ⟨x,hx,fun h => hn (d.contacts.subset ⟨hx,h⟩)⟩
  rw [eq] at hL hopen hdense ⊢
  exact oriented_boundary_chart hd (Slit.reindex hs) hu ca ia hf hdis hQ hsub'
    hclosed hL hopen hdense ext

end Quadrisecants.Separator
