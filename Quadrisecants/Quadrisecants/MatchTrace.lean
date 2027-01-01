import Quadrisecants.MatchCircle

namespace Quadrisecants.Double

open Set
open scoped unitInterval

/-- Two complementary arcs of the unit circle tracing the same parametrized arc. -/
structure Sheets {X : Type*} (a : I → X) (f : ℂ → X) where
  p : I → ↥S
  q : I → ↥S
  cp : Continuous p
  cq : Continuous q
  ip : Function.Injective p
  iq : Function.Injective q
  h0 : p 0 = q 0
  h1 : p 1 = q 1
  cover : range p ∪ range q = univ
  meet : range p ∩ range q = {p 0, p 1}
  fp : ∀ t, f (p t) = a t
  fq : ∀ t, f (q t) = a t

/-- Matching the two pairs of sheets identifies the fibers of their boundary maps. -/
theorem Sheets.matching {X : Type*} {a b : I → X} {f g : ℂ → X}
    (d : Sheets a f) (e : Sheets b g) (ia : Function.Injective a)
    (ib : Function.Injective b) :
    ∃ h : ↥S ≃ₜ ↥S, ∀ x y : ↥S, f x = f y ↔ g (h x) = g (h y) := by
  obtain ⟨h, hp, hq⟩ := match_arcs d.cp d.cq d.ip d.iq d.h0 d.h1 d.cover d.meet
    e.cp e.cq e.ip e.iq e.h0 e.h1 e.cover e.meet
  have trace (x : ↥S) : ∃ t : I, f x = a t ∧ g (h x) = b t := by
    rcases d.cover.symm.subset (mem_univ x) with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t, d.fp t, by rw [hp, e.fp]⟩
    · exact ⟨t, d.fq t, by rw [hq, e.fq]⟩
  refine ⟨h, fun x y ↦ ?_⟩
  obtain ⟨s, fx, gx⟩ := trace x
  obtain ⟨t, fy, gy⟩ := trace y
  rw [fx, fy, gx, gy, ia.eq_iff, ib.eq_iff]

end Quadrisecants.Double
