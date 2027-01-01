import Quadrisecants.SpinTransport
import Mathlib.Topology.Homotopy.Contractible

namespace Quadrisecants.Spin

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- A nullhomotopy in the punctured target would transport a constant
section back to the given map. -/
theorem not_nullhomotopic (f : C(X, {v : ℂ × ℝ // v ≠ 0}))
    (h : ¬ Section (fun x => (f x).val)) : ¬ f.Nullhomotopic := by
  rintro ⟨v, ⟨H⟩⟩
  have e := transport (fun p : X × unitInterval => (H (p.2, p.1)).val)
    (H.continuous.comp (continuous_snd.prodMk continuous_fst)).subtype_val
    (fun p => (H (p.2, p.1)).property)
  simp only [H.apply_zero, H.apply_one, ContinuousMap.const_apply] at e
  exact h (e.mpr (constant_section v.property))

/-- A map without a section cannot factor through a contractible space
by a nonvanishing map. -/
theorem no_extension {Y : Type*} [TopologicalSpace Y] [ContractibleSpace Y]
    (i : X → Y) (ci : Continuous i) (f : X → ℂ × ℝ) (h : ¬ Section f) :
    ¬ ∃ g : Y → ℂ × ℝ, Continuous g ∧ (∀ y, g y ≠ 0) ∧ ∀ x, g (i x) = f x := by
  rintro ⟨g, cg, ng, hg⟩
  let G : C(Y, {v : ℂ × ℝ // v ≠ 0}) := ⟨fun y => ⟨g y, ng y⟩, cg.subtype_mk ng⟩
  let I : C(X, Y) := ⟨i, ci⟩
  refine not_nullhomotopic (G.comp I) ?_ (((id_nullhomotopic Y).comp_right G).comp_left I)
  change ¬ Section (fun x => g (i x))
  rwa [funext hg]

end Quadrisecants.Spin
