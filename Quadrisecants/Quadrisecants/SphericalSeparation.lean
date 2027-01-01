import Quadrisecants.ApproachSigns
import Quadrisecants.SphericalArc
import Quadrisecants.ChartSquare
import Quadrisecants.Planar

/-!
# The fold chart from the planar arc straightening theorem

In ambient dimension three no additional separation theorem about the
incoming paths is needed. The only topological input left in this
reduction is straightening a single simple arc of the plane.
-/

namespace Quadrisecants.Slit

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem separates (hd : Module.finrank ℝ E = 3) (hs : Straightening) :
    Planar.Separates E := by
  intro h α l u r β hi
  obtain ⟨k,e,ht,a,ha,b,hb,heq,hsub,hc,he⟩ := spherical_arc hd hi
  let f := e ∘ k
  have hlr := hi.lu.trans hi.ur
  have hlb := hlr.trans hb.1
  have har := ha.2.trans hlr
  have li : Icc l u ⊆ Icc a b := Icc_subset_Icc ha.2.le (hi.ur.trans hb.1).le
  have L : Ico a l ⊆ Icc a b := Ico_subset_Icc_self.trans (Icc_subset_Icc_right hlb.le)
  have R : Ioc r b ⊆ Icc a b := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left har.le)
  have simple : InjOn f (Icc l u) := fun x hx y hy eq =>
    hi.simple hx hy ((he x (li hx) y (li hy)).mp eq)
  have base : f l = f r := (he l ⟨ha.2.le,hlb.le⟩ r ⟨har.le,hb.1.le⟩).mpr hi.base
  have left (s : ℝ) (h' : s ∈ Ico a l) : f s ∉ f '' Icc l u := by
    rintro ⟨t,h₁,eq⟩
    exact hi.avoid_left s ⟨ha.1.trans h'.1,h'.2⟩ ⟨t,h₁,(he t (li h₁) s (L h')).mp eq⟩
  have right (s : ℝ) (h' : s ∈ Ioc r b) : f s ∉ f '' Icc l u := by
    rintro ⟨t,h₁,eq⟩
    exact hi.avoid_right s ⟨h'.1,h'.2.trans hb.2⟩ ⟨t,h₁,(he t (li h₁) s (R h')).mp eq⟩
  have diff : Disjoint (f '' Ico a l) (f '' Ioc r b) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,h₁,rfl⟩ ⟨t,h₂,eq⟩
    exact disjoint_left.mp hi.separate ⟨s,⟨ha.1.trans h₁.1,h₁.2⟩,rfl⟩
      ⟨t,⟨h₂.1,h₂.2.trans hb.2⟩,(he t (R h₂) s (L h₁)).mp eq⟩
  obtain ⟨H,σ,hσ,hline,x,hx,y,hy,hup,hdown⟩ :=
    plane_signs hs ha.2 hi.lu hi.ur hb.1 hc simple base left right diff
  have sub := Icc_subset_Icc hx.1 hy.2
  refine horizontal e H σ (k := k) ht hσ hx.2 hy.1
    (hi.cont.mono (sub.trans (Icc_subset_Icc ha.1 hb.2)))
    (fun t h' => heq t (sub h')) (hsub.mono_left sub) ?_ ?_ ?_
  · intro t h'
    obtain ⟨s,hs',e'⟩ := hline h'
    exact ⟨⟨hx.2.le.trans h'.1,h'.2.trans (hi.ur.trans hy.1).le⟩,s,hs',e'.symm⟩
  · intro t h'
    exact ⟨⟨h'.1,(h'.2.trans (hlr.trans hy.1)).le⟩,hup t h'⟩
  · intro t h'
    exact ⟨⟨((hx.2.trans hlr).trans h'.1).le,h'.2⟩,hdown t h'⟩

end Quadrisecants.Slit
