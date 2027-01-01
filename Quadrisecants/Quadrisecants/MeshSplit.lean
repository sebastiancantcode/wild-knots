import Quadrisecants.MeshChains

/-!
# Splitting sufficiently fine chains

When a closed cell in the support lies in either of two open sets,
a chain can be partitioned at that stage. Both resulting chains can
be refined indefinitely while retaining their respective supports.
-/

namespace Quadrisecants.Mesh
open Filter Set
noncomputable section

variable {M : Type*} [AddCommGroup M] {r : M →+ M} {A B C : ℕ → AddSubgroup M}

def stage (r : M →+ M) (k : ℕ) (x : M) : Limit M :=
  Germ.ofFun fun i => r^[i-k] x

theorem stage_add (k : ℕ) (x y : M) :
    stage r k (x+y) = stage r k x + stage r k y := by
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun i => ?_
  change r^[i-k] (x+y) = r^[i-k] x + r^[i-k] y
  induction (i-k) with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]

def Stable (r : M →+ M) (A : ℕ → AddSubgroup M) :=
  ∀ i x, x ∈ A i → r x ∈ A (i+1)

theorem stage_mem (h : Stable r A) (k : ℕ) (x : M) (hx : x ∈ A k) :
    stage r k x ∈ chains r A := by
  refine ⟨fun i => r^[i-k] x,rfl,?_⟩
  filter_upwards [eventually_ge_atTop k] with i hi
  have step (n : ℕ) : r^[n] x ∈ A (k+n) := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact h (k+n) _ ih
  constructor
  · rw [show i + 1 - k = i - k + 1 by omega, Function.iterate_succ_apply']
  · simpa only [Nat.add_sub_of_le hi] using step (i-k)

theorem stage_eq {f : ℕ → M} (k : ℕ) (h : ∀ i ≥ k, f (i+1) = r (f i)) :
    stage r k (f k) = Germ.ofFun f := by
  apply Germ.coe_eq.mpr
  filter_upwards [eventually_ge_atTop k] with i hi
  induction i, hi using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    rw [show i + 1 - k = i - k + 1 by omega,Function.iterate_succ_apply',ih,h i hi]

theorem chains_mono (sub : ∀ i, A i ≤ B i) : chains r A ≤ chains r B := by
  rintro _ ⟨f,rfl,hf⟩
  exact ⟨f,rfl,hf.mono fun n h => ⟨h.1,sub n h.2⟩⟩

theorem chains_inter (h : ∀ i x, x ∈ A i → x ∈ B i → x ∈ C i)
    {z : Limit M} (ha : z ∈ chains r A) (hb : z ∈ chains r B) : z ∈ chains r C := by
  obtain ⟨f,rfl,hf⟩ := ha
  obtain ⟨g,e,hg⟩ := hb
  refine ⟨f,rfl,?_⟩
  filter_upwards [hf,hg,Germ.coe_eq.mp e] with n a b eq
  exact ⟨a.1,h n _ a.2 (eq ▸ b.2)⟩

theorem chains_split (ha : Stable r A) (hb : Stable r B)
    (sub : ∀ f : ℕ → M, (∀ᶠ i in atTop, f (i+1) = r (f i) ∧ f i ∈ C i) →
      ∀ᶠ i in atTop, ∃ a ∈ A i, ∃ b ∈ B i, a+b = f i)
    {x : Limit M} (hx : x ∈ chains r C) : ∃ a ∈ chains r A, ∃ b ∈ chains r B, a + b = x := by
  obtain ⟨f,rfl,hf⟩ := hx
  obtain ⟨m,hm⟩ := eventually_atTop.1 hf
  obtain ⟨i,hi,a,h₁,b,h₂,e⟩ := ((eventually_ge_atTop m).and (sub f hf)).exists
  refine ⟨_,stage_mem ha i a h₁,_,stage_mem hb i b h₂,?_⟩
  rw [← stage_add,e]
  exact stage_eq i (fun j hj => (hm j (hi.trans hj)).1)

end
end Quadrisecants.Mesh
