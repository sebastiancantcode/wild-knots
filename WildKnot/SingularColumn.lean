module

public import WildKnot.SingularFinite

@[expose] public section

/-!
# Operators with at most one output per column

Extend a partially defined map of generators by zero. Laurent scalars of
order zero preserve the filtration estimate on generator weights.
-/

namespace WildKnot.Chains
noncomputable section
open Set

variable {ι κ : Type} {w : ι → ℝ} {v : κ → ℝ} {s : ℝ}
  {S : Set ι} (f : S → κ) (c : Coeff) (hc : c.order = 0)
  (hf : ∀ i : S, w i.val + s ≤ v (f i))

def sparseColumn (f : S → κ) (c : Coeff) (hc : c.order = 0)
    (hf : ∀ i : S, w i.val + s ≤ v (f i)) : Operator w v s := by
  classical
  exact {
    entry i j := if hi : i ∈ S then if j = f ⟨i,hi⟩ then c else 0 else 0
    finite i := by
      by_cases hi : i ∈ S
      · apply (Set.finite_singleton (f ⟨i,hi⟩)).subset
        intro j hj
        exact by_contra fun h => hj (by simp [hi,show j ≠ f ⟨i,hi⟩ from h])
      · simp [hi,Function.support]
    bound i j h := by
      by_cases hi : i ∈ S
      · have he : j = f ⟨i,hi⟩ := by_contra fun hn => h (by simp [hi,hn])
        simpa [hi,he,hc] using hf ⟨i,hi⟩
      · exact (h (by simp [hi])).elim }

theorem sparseColumn_support (i : S) (j : κ)
    (h : (sparseColumn f c hc hf).entry i.val j ≠ 0) : j = f i := by
  classical
  exact by_contra (fun hn => h (by simp [sparseColumn,i.property,hn]))

theorem sparseColumn_atom (i : S) :
    (sparseColumn f c hc hf).linear (atom w i.val) = c • atom v (f i) := by
  classical
  apply Subtype.ext
  funext j
  rw [atom,Operator.column,Submodule.coe_smul,Pi.smul_apply,atom_val]
  simp [sparseColumn,i.property,mul_ite]

end
end WildKnot.Chains
