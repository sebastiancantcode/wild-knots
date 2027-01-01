import Quadrisecants.BasedFrame
import Quadrisecants.AffinePath

/-! Transport of the transition functions of an action recovers
the original action of the fundamental group in every based chart. -/

namespace Quadrisecants.Trace.BasedFrame
open Set

variable {Y ι M : Type*} [TopologicalSpace Y] {o : Y} {U : ι → Set Y}
  (F : BasedFrame o U) (a : FundamentalGroup Y o → M → M)
  (unit : ∀ v, a 1 v = v)
  (mul : ∀ g h v, a (g*h) v = a g (a h v))

include unit mul in
theorem system [LocallyPathConnectedSpace Y] (op : ∀ i, IsOpen (U i))
    (cv : ∀ y, ∃ i, y ∈ U i) :
    System U (fun i j y => a (F.change i j y)) := by
  refine ⟨op,cv,fun i j v => F.locally op i j (fun g => a g v),?_,?_⟩
  · intro i y _ v
    rw [F.change_self, unit]
  · intro i j k y _ _ _ v
    rw [← mul, F.change_mul]

include unit mul in
theorem transport_word (H : System U (fun i j y => a (F.change i j y)))
    {x y : Y} (p : Path.Homotopic.Quotient x y) {i j} (hi : x ∈ U i) (hj : y ∈ U j)
    (v : M) : H.transport p hi hj v = a (F.word p i j) v := by
  refine chart_induction H.opens H.cover
    (fun {_ _} p {i j} h k => ∀ w, H.transport p h k w = a (F.word p i j) w)
    ?_ ?_ ?_ p hi hj v
  · intro x i j h k w
    exact H.transport_refl h k w
  · intro x y p i h k hp w
    rw [H.transport_chart p h k hp, F.word_chart p i hp, unit]
  · intro x y z p q i j k h h' h'' hp hq w
    rw [H.transport_trans p q h h' h'', hp, hq, F.word_trans p q i j k, mul]

include unit mul in
theorem transport_loop (H : System U (fun i j y => a (F.change i j y)))
    (p : FundamentalGroup Y o) {i} (hi : o ∈ U i) (v : M) :
    H.transport (FundamentalGroup.toPath p) hi hi v = a p v := by
  rw [F.transport_word a unit mul H, F.word_loop]

end Quadrisecants.Trace.BasedFrame
