import Quadrisecants.Joining
import Quadrisecants.Crosscut
import Quadrisecants.PairCut

/-!
# Separation of the full terminal paths

If any two points on the trimmed approaches could be joined in the
complement, adjoining the earlier pieces would join the two entrances.
The crossing theorem excludes such a path.
-/

namespace Quadrisecants.Slit

open Set

variable {ρ : ℝ} {γ η : ℝ → ℂ} (D : Pair ρ γ η)

def Pair.free : Set ℂ := {z | ‖z‖ ≤ ρ ∧ z ∉ ray ∧ z ∉ D.arc.g '' Ico 0 1}

theorem Pair.left_free : MapsTo γ (Ico D.r 1) D.free := by
  intro t ht
  refine ⟨(D.left t ht).1,(D.left t ht).2,?_⟩
  rintro ⟨s,hs,he⟩
  exact D.arc.avoids s hs (.inl ⟨t,Ico_subset_Icc_self ht,he.symm⟩)

theorem Pair.right_free : MapsTo η (Ico D.s 1) D.free := by
  intro t ht
  refine ⟨(D.right t ht).1,(D.right t ht).2,?_⟩
  rintro ⟨s,hs,he⟩
  exact D.arc.avoids s hs (.inr ⟨t,Ico_subset_Icc_self ht,he.symm⟩)

theorem Pair.separate (hp : 0 < ρ) (hg : Approach ρ γ) (he : Approach ρ η)
    {x y : ℝ} (hx : x ∈ Ico D.r 1) (hy : y ∈ Ico D.s 1) :
    ¬ JoinedIn D.free (γ x) (η y) := by
  intro hj
  have cg := hg.cont.mono (Icc_subset_Icc D.hr.1 hx.2.le)
  have ce := he.cont.mono (Icc_subset_Icc D.hs.1 hy.2.le)
  have mg := D.left_free.mono_left (Icc_subset_Ico_right hx.2)
  have me := D.right_free.mono_left (Icc_subset_Ico_right hy.2)
  obtain ⟨β,hβ,h₀,h₁,hm⟩ := join_intervals hx.1 hy.1 cg mg ce me hj
  obtain ⟨u,hu,v,hv,e⟩ := D.arc.cross hp D.ha D.hb hβ
    (h₀.trans D.first) (h₁.trans D.last) (fun t ht => ⟨(hm ht).1,(hm ht).2.1⟩)
  exact (hm hv).2.2 ⟨u,hu,e⟩

end Quadrisecants.Slit
