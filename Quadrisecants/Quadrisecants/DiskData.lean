import Quadrisecants.JordanArc
import Quadrisecants.BoundaryUnique
import Quadrisecants.RawDisk
import Quadrisecants.LightDisk

/-!
# Boundary consequences of a continuous disk parametrization

The initial parametrization may collapse boundary intervals. Factoring
out its pauses changes only the parametrization. The new map has singleton
fibers over all non-cut points of the obstacle on the boundary. The same
disk theorem also recovers the full boundary arc statement.
-/

namespace Quadrisecants.Face

open Set Metric

variable {X : Type*} [MetricSpace X] {P U : Set X}

structure DiskData (P U : Set X) where
  f : ℂ → X
  cont : ContinuousOn f (closedBall 0 1)
  inj : InjOn f (ball 0 1)
  opened : ∀ W ⊆ ball 0 1, IsOpen W → IsOpen (f '' W)
  interior : f '' ball 0 1 = U
  boundary : MapsTo f (sphere 0 1) P
  covers : f '' closedBall 0 1 = closure U
  light : ∀ W : Set ℂ, IsOpen W → (W ∩ sphere 0 1).Nonempty →
    (f '' (W ∩ sphere 0 1)).Nontrivial

theorem disk_data (charts : ∀ o : X, Nonempty (({o}ᶜ : Set X) ≃ₜ ℂ))
    (h : DiskTheorem X) (hp : PathDomain P U) : Nonempty (DiskData P U) := by
  obtain ⟨φ,c,i,o,u⟩ := h _ _ hp
  obtain ⟨_,_,hn⟩ := disk_boundary charts hp c i o u
  obtain ⟨ψ,hc,hi,ho,hu,hl⟩ := Reclock.light_disk c i o hn
  obtain ⟨hb,he,_⟩ := disk_boundary charts hp hc hi ho (hu.trans u)
  exact ⟨⟨ψ,hc,hi,ho,hu.trans u,hb,he,hl⟩⟩

variable [CompactSpace X]

theorem DiskData.unique (d : DiskData P U) (charts : ∀ o : X, Nonempty (({o}ᶜ : Set X) ≃ₜ ℂ))
    (hd : Disjoint U P) {z : X} (hz : z ∈ P) (hn : IsPreconnected (P \ {z})) :
    (closedBall 0 1 ∩ d.f ⁻¹' {z}).Subsingleton :=
  Jordan.single_fiber charts d.cont d.inj (d.opened _ Subset.rfl isOpen_ball)
    d.boundary (d.interior.symm ▸ hd) d.light hz hn

theorem DiskTheorem.extension (h : DiskTheorem X)
    (charts : ∀ o : X, Nonempty (({o}ᶜ : Set X) ≃ₜ ℂ)) : Extension X := by
  intro P U hp
  obtain ⟨d⟩ := disk_data charts h hp
  exact ⟨d.f,d.cont,d.inj,d.opened,d.interior,d.boundary,d.covers.symm.subset,
    fun _ hz => d.unique charts (Jordan.domain_bounds hp).1 hz.1⟩

theorem DiskTheorem.arc_boundary (h : DiskTheorem X)
    (charts : ∀ o : X, Nonempty (({o}ᶜ : Set X) ≃ₜ ℂ)) : ArcBoundary X :=
  Jordan.arc_boundary charts (h.extension charts)

end Quadrisecants.Face
