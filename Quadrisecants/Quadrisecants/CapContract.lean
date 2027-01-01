import Mathlib.Topology.Homotopy.Contractible

namespace Quadrisecants.Columns

open ContinuousMap

/-- Vertical interpolation to a common height exhibits the cap as homotopy
equivalent to its base. -/
theorem contract_cap {T : Type*} [TopologicalSpace T] [ContractibleSpace T]
    (S : Set (T × ℝ)) (c : ℝ) (h : ∀ x, (x,c) ∈ S)
    (hc : ∀ x z, (x,z) ∈ S → ∀ u ∈ Set.Icc (0 : ℝ) 1, (x,(1-u)*z+u*c) ∈ S) :
    ContractibleSpace S := by
  let p : C(S, T) := ⟨fun v => v.val.1, continuous_subtype_val.fst⟩
  let s : C(T, S) := ⟨fun x => ⟨(x,c), h x⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  have slide : (ContinuousMap.id S).Homotopic (s.comp p) := by
    refine ⟨{ toFun := fun v => ⟨(v.2.val.1, (1 - (v.1 : ℝ)) * v.2.val.2 + v.1 * c),
                hc _ _ v.2.property _ v.1.property⟩
              continuous_toFun := ?_
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · fun_prop
    · intro v
      apply Subtype.ext
      change (v.val.1, (1 - (0 : ℝ)) * v.val.2 + 0 * c) = v.val
      simp
    · intro v
      apply Subtype.ext
      change (v.val.1, (1 - (1 : ℝ)) * v.val.2 + 1 * c) = (v.val.1, c)
      simp
  let e : S ≃ₕ T := ⟨p, s, slide.symm, Homotopic.refl (ContinuousMap.id T)⟩
  exact e.contractibleSpace

end Quadrisecants.Columns
