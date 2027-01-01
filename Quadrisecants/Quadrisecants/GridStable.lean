import Quadrisecants.GridSupport

/-! Local constancy requires control only on exposed edges. The same
vertex correction works for both directions of every incident edge. -/

namespace Quadrisecants.Grid.Diagram
open Set Family Face Filter
open scoped Topology
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (D : Diagram f) {y : Y} {c : X → ℤ} {w : Field} {n : ℕ}

def correction (y z : Y) (n : ℕ) : Field := fun i j =>
  adj (phaseOf (D.d y) (x D.R n i) (t D.R n j))
    (phaseOf (D.d z) (x D.R n i) (t D.R n j))

theorem value_near (h : Marks f D.p D.R y c n w) :
    ∀ᶠ z in 𝓝 y, D.value z n w = D.value y n w := by
  have H : ∀ᶠ z in 𝓝 y, ∀ i : Fin n, ∀ j : Fin (n+1), exposed n (w i) j →
      (D.field z n).h i j = (D.field y n).h i j +
        (D.correction y z n (i.val+1) j - D.correction y z n i j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : exposed n (w i) j
    · have hc := D.along (continuous_id.prodMk continuous_const) (horizontal D.R i.isLt e.le)
      have hf := inc_near (p := fun z s => D.d z (s,t D.R n j)) y
        (node_mono D.R.lr.le n (Nat.le_succ i.val)) hc (D.horizontal_ne h i.isLt e)
      exact hf.mono fun _ he _ => he
    · exact Eventually.of_forall fun _ h' => (e h').elim
  have V : ∀ᶠ z in 𝓝 y, ∀ j : Fin n, ∀ i : Fin (n+1),
      exposed n (fun k => w k j) i →
      (D.field z n).v i j = (D.field y n).v i j +
        (D.correction y z n i (j.val+1) - D.correction y z n i j) := by
    refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
    by_cases e : exposed n (fun k => w k j) i
    · have hc := D.along (continuous_const.prodMk continuous_id) (vertical D.R e.le j.isLt)
      have hf := inc_near (p := fun z s => D.d z (x D.R n i,s)) y
        (node_mono (neg_le_self D.R.ht.le) n (Nat.le_succ j.val)) hc (D.vertical_ne h e j.isLt)
      exact hf.mono fun _ he _ => he
    · exact Eventually.of_forall fun _ h' => (e h').elim
  filter_upwards [H,V] with z hz vz
  exact Grid.compare (D.field y n) (D.field z n) (D.correction y z n)
    (fun i hi j hj => hz ⟨i,hi⟩ ⟨j,Nat.lt_succ_of_le hj.le⟩ hj)
    (fun j hj i hi => vz ⟨j,hj⟩ ⟨i,Nat.lt_succ_of_le hi.le⟩ hi)

end
end Quadrisecants.Grid.Diagram
